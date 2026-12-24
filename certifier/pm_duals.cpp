// Packings from PyMatching's own dual solution (sparse blossom, unmodified sources of version 2.4.0).
//
//   pm_duals DEM SHOTS CLASSES OUT STATS
//   pm_duals robust LOWER SHOTS UPPER OUT [NODES [LOOK]]
//   pm_duals path A SHOTS B OUT E
//   pm_duals span DEM SHOTS LIST OUT NODES
//
// `robust` and `span` also write OUT.ns, the time in nanoseconds that each shot took.
//
// First form: CLASSES has one line per shot, the class (0 or 1) to bound from below. OUT gets one packing per shot. Second form: OUT
// gets the shots of a certificate for the box between two models with the same mechanisms (docs/FORMAT.md), found as in certify.cpp. With NODES,
// shots that this leaves undecided get a branch certificate if a tree with at most that many nodes is found.
// To choose the mechanism of a branch, LOOK candidates are tried one step ahead (default 8; 1 takes the first candidate). Third form: the same for all
// models a * A + b * B, whose weights are rounded down by at most E units. Fourth form: for the set of models that the files in LIST
// generate; every line of LIST is `point FILE` or `direction FILE`.
//
// The decoder runs with the observable as one more detector, which fired or not depending on the class. When it stops, every region of
// its dual solution is written out as the nested row sets through which it grew; the decoder stores these sets, so no distances are
// computed here. The weights are used as they are if they are below 2^24, the range that PyMatching itself uses. Larger ones are divided
// and rounded down, so that the packing stays feasible for the original weights; its value is then lower by the rounding.
//
// Build: see scripts/build_pm_duals.sh.
// Nothing here is trusted: qeccheck re-checks every packing.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

#include "pymatching/sparse_blossom/driver/mwpm_decoding.h"
using namespace std;
typedef int64_t ll;

void process_timeline_until_completion(pm::Mwpm&, const vector<uint64_t>&);
pm::MatchingResult shatter_blossoms_for_all_detection_events_and_extract_obs_mask_and_weight(pm::Mwpm&, const vector<uint64_t>&);

[[noreturn]] static void die(const string& s) { cerr << "pm_duals: " << s << "\n"; exit(2); }

struct Problem {
  int m, n;
  vector<ll> w;                             // weight of every mechanism
  vector<int> phi, twist;                   // boundary splitting, as in certify.cpp
  map<pair<int, int>, vector<int>> edges;   // mechanisms on the same two nodes; -1 is the boundary, m the observable
  vector<pair<int, int>> ends;              // of every mechanism; second < 0 if it changes nothing
  ll unit = 1;                              // one step of the decoder's weights, which must be even

  explicit Problem(const char* path) {
    ifstream f(path); string t, line; int k;
    getline(f, line); f >> t >> m >> n >> k;
    if (line != "qecdem 1" || k != 1) die("bad error model");
    vector<vector<int>> det(n); vector<int> obs(n); w.resize(n);
    vector<vector<pair<int, int>>> nb(m);
    for (int j = 0; j < n; ++j) {
      int a, o;
      f >> t >> w[j] >> a; det[j].resize(a); for (int& x : det[j]) f >> x;
      f >> o; obs[j] = o; for (int i = 0; i < o; ++i) f >> a;
      if (!f || det[j].size() > 2 || w[j] < 0 || w[j] % 2) die("bad mechanism");
      if (det[j].size() == 2) { nb[det[j][0]].push_back({det[j][1], o}); nb[det[j][1]].push_back({det[j][0], o}); }
    }
    phi.assign(m, -1);
    for (int r = 0; r < m; ++r) if (phi[r] < 0) {
      vector<int> stack = {r}; phi[r] = 0;
      while (!stack.empty()) {
        int x = stack.back(); stack.pop_back();
        for (auto [y, o] : nb[x]) {
          if (phi[y] < 0) { phi[y] = phi[x] ^ o; stack.push_back(y); }
          else if (phi[y] != (phi[x] ^ o)) die("not matchable by boundary splitting");
        }
      }
    }
    for (int x = 0; x < m; ++x) if (phi[x]) twist.push_back(x);
    ends.assign(n, {-1, -1});
    for (int j = 0; j < n; ++j) {
      int ob = obs[j]; for (int x : det[j]) ob ^= phi[x];
      int a = det[j].empty() ? -1 : det[j][0], b = det[j].size() == 2 ? det[j][1] : ob ? m : -1;
      if (a == b) continue;
      if (a > b) swap(a, b);
      edges[{a, b}].push_back(j); ends[j] = {a, b};
    }
    fit(w);
  }
  void fit(const vector<ll>& v) { for (ll x : v) unit = max(unit, x / 2 / ((1 << 24) - 1) + 1); }

  // Detection events of a shot for one class.
  vector<uint64_t> events(const vector<int>& fired, int cls) const {
    vector<uint64_t> T(fired.begin(), fired.end());
    for (int x : fired) cls ^= phi[x];
    if (cls) T.push_back(m);
    return T;
  }
  string twistLine() const {
    if (twist.empty()) return "";
    string s = "twist " + to_string(m) + " " + to_string(twist.size()); for (int x : twist) s += " " + to_string(x);
    return s + "\n";
  }
};

struct Packing { string text; ll value; size_t sets; ll decode, write; };

class Decoder {
  const Problem& P;
  vector<ll> w;
  pm::Mwpm mwpm;

  ll weight(const vector<int>& js) const { ll x = INT64_MAX; for (int j : js) x = min(x, w[j]); return x / 2 / P.unit * 2; }
  template <class G> G graph(G g) const {
    for (auto& [ab, js] : P.edges) if (ab.first < 0) g.add_boundary_edge(ab.second, weight(js), {}); else g.add_edge(ab.first, ab.second, weight(js), {});
    return g;
  }
  template <class V> static void put(V& nodes, pair<int, int> ab, ll x) {
    auto one = [&](int u, typename V::value_type* to) { auto& v = nodes[u]; for (size_t i = 0; i < v.neighbors.size(); ++i) if (v.neighbors[i] == to) v.neighbor_weights[i] = x; };
    one(ab.second, ab.first < 0 ? nullptr : &nodes[ab.first]);
    if (ab.first >= 0) one(ab.first, &nodes[ab.second]);
  }

 public:
  Decoder(const Problem& P, const vector<ll>& w) : P(P), w(w),
    mwpm(pm::GraphFlooder(graph(pm::MatchingGraph(P.m + 1, 1))), pm::SearchFlooder(graph(pm::SearchGraph(P.m + 1)))) {}

  // Give the mechanisms in `fault` their weights from `v`.
  void set(const vector<int>& fault, const vector<ll>& v) {
    for (int j : fault) w[j] = v[j];
    for (int j : fault) if (P.ends[j].second >= 0) {
      ll x = weight(P.edges.at(P.ends[j]));
      put(mwpm.flooder.graph.nodes, P.ends[j], x); put(mwpm.search_flooder.graph.nodes, P.ends[j], x);
    }
  }

  // Give the mechanisms in `fixed` the weight `x`, or their weights from `v` again.
  void fill(const vector<int>& fixed, ll x) { vector<ll> v(w); for (int j : fixed) v[j] = x; set(fixed, v); }

  // A lightest fault for these detection events, mechanisms in increasing order.
  vector<int> lightest(const vector<uint64_t>& T) {
    vector<int64_t> e; pm::decode_detection_events_to_edges(mwpm, T, e);
    vector<int> f;
    for (size_t i = 0; i < e.size(); i += 2) {
      auto& js = P.edges.at({int(min(e[i], e[i + 1])), int(max(e[i], e[i + 1]))});
      f.push_back(*min_element(js.begin(), js.end(), [&](int a, int b) { return w[a] < w[b]; }));
    }
    sort(f.begin(), f.end());
    return f;
  }

  Packing pack(const vector<uint64_t>& T) {
    auto now = [] { return chrono::steady_clock::now(); };
    auto ns = [](auto d) { return ll(chrono::duration_cast<chrono::nanoseconds>(d).count()); };
    auto t0 = now();
    process_timeline_until_completion(mwpm, T);
    auto t1 = now();
    // One item per set: multiplicity, rows that are new in it, and the maximal sets inside it.
    struct Item { ll y; vector<int> own, kids; size_t size = 0, score = 0; int next = -1; };
    vector<Item> items; ll value = 0;
    // Nodes that a region reached at the very end of its growth are in none of its sets; `late` hands them to the enclosing one.
    auto walk = [&](auto& self, pm::GraphFillRegion* R, vector<int>& late) -> vector<int> {
      vector<int> kids, inner;
      for (auto& ch : R->blossom_children) { auto k = self(self, ch.region, inner); kids.insert(kids.end(), k.begin(), k.end()); }
      ll radius = R->radius.y_intercept();
      vector<pair<ll, int>> own;
      for (int v : inner) own.push_back({0, v});
      for (auto* v : R->shell_area) own.push_back({v->radius_of_arrival, int(v - &mwpm.flooder.graph.nodes[0])});
      sort(own.begin(), own.end());
      size_t i = 0;
      for (ll at = 0; at < radius;) {
        size_t j = i; while (j < own.size() && own[j].first <= at) ++j;
        ll upto = j < own.size() ? min(radius, own[j].first) : radius;
        Item it; it.y = (upto - at) * P.unit; it.kids = kids; it.size = j - i;
        for (; i < j; ++i) it.own.push_back(own[i].second);
        for (int c : kids) { it.size += items[c].size; if (it.next < 0 || items[c].score > items[it.next].score) it.next = c; }
        it.score = it.size + (it.next < 0 ? 0 : items[it.next].score);
        value += it.y; at = upto; kids = {int(items.size())}; items.push_back(move(it));
      }
      for (; i < own.size(); ++i) late.push_back(own[i].second);
      return kids;    // of a blossom that did not grow: its children, which belong to the next set
    };
    vector<pm::GraphFillRegion*> tops;
    for (auto x : T) tops.push_back(mwpm.flooder.graph.nodes[x].region_that_arrived_top);
    sort(tops.begin(), tops.end()); tops.erase(unique(tops.begin(), tops.end()), tops.end());
    vector<int> roots;
    for (auto* R : tops) { vector<int> late; auto k = walk(walk, R, late); roots.insert(roots.end(), k.begin(), k.end()); }
    // The path with the greatest total size becomes a chain if it is long, everything else a tree, as in certify.cpp.
    string s;
    auto num = [&](ll x) { s += ' '; s += to_string(x); };
    int top = -1;
    for (int r : roots) if (top < 0 || items[r].score > items[top].score) top = r;
    vector<int> chain, rest;
    if (top >= 0 && items[top].score >= size_t(P.m + 2)) for (int i = top; i >= 0; i = items[i].next) chain.push_back(i);
    for (int r : roots) if (chain.empty() || r != top) rest.push_back(r);
    reverse(chain.begin(), chain.end());
    vector<int> rows;
    auto collect = [&](auto& self, int i) -> void { rows.insert(rows.end(), items[i].own.begin(), items[i].own.end()); for (int c : items[i].kids) self(self, c); };
    if (!chain.empty()) { s += " C"; num(chain.size()); }
    for (int i : chain) {
      rows = items[i].own;
      for (int c : items[i].kids) if (c != items[i].next) { collect(collect, c); rest.push_back(c); }
      num(items[i].y); num(rows.size()); for (int x : rows) num(x);
    }
    if (chain.empty() || !rest.empty()) {
      s += " T"; num(items.size() - chain.size());
      auto post = [&](auto& self, int i) -> void {
        for (int c : items[i].kids) self(self, c);
        num(items[i].kids.size()); num(items[i].y); num(items[i].own.size()); for (int x : items[i].own) num(x);
      };
      for (int r : rest) post(post, r);
    }
    auto t2 = now();
    auto res = shatter_blossoms_for_all_detection_events_and_extract_obs_mask_and_weight(mwpm, T);
    auto t3 = now();
    if (res.weight * P.unit != value) die("dual value differs from the weight of the matching");
    return {s, value, items.size(), ns(t1 - t0 + (t3 - t2)), ns(t2 - t1)};
  }
};

// Writes the time since the last call, one line per shot.
class Clock {
  ofstream out; chrono::steady_clock::time_point last;
 public:
  explicit Clock(const char* file) : out(string(file) + ".ns"), last(chrono::steady_clock::now()) {}
  void lap() { auto now = chrono::steady_clock::now(); out << chrono::duration_cast<chrono::nanoseconds>(now - last).count() << "\n"; last = now; }
};

struct Shots {
  ifstream f; string line, t; vector<int> fired; int pred;
  explicit Shots(const char* path) : f(path) { getline(f, line); if (line != "qecshots 1") die("bad shots"); }
  bool next() {
    if (!getline(f, line) || line == "end") return false;
    istringstream is(line); int c; is >> t >> c; fired.resize(c); for (int& x : fired) is >> x;
    is >> pred; if (!is) die("bad shot");
    return true;
  }
};

static ll total(const vector<int>& f, const vector<ll>& w) { ll x = 0; for (int j : f) x += w[j]; return x; }

// Search for a branch certificate (docs/FORMAT.md). `L` holds the weights `lo`, `H` holds `hi`; both are left as they were found.
class Brancher {
  const Problem& P; const vector<ll>&lo, &hi; Decoder &L, &H;
  const vector<uint64_t> own, other;
  const int limit, look; const ll big;
  vector<vector<int>> pool;       // faults of the predicted class found so far
  int nodes = 0;
  string text;

  // Lower weights of F without W minus upper weights of W without F; both lists are sorted.
  ll value(const vector<int>& F, const vector<int>& W) const {
    ll x = 0; size_t i = 0, k = 0;
    while (i < F.size() || k < W.size()) {
      if (k == W.size() || (i < F.size() && F[i] < W[k])) x += lo[F[i++]];
      else if (i == F.size() || W[k] < F[i]) x -= hi[W[k++]];
      else ++i, ++k;
    }
    return x;
  }
  // What is left of the other class when the mechanisms in `used` have acted.
  vector<uint64_t> rest(const vector<int>& used) const {
    map<int, int> odd; for (auto x : other) odd[int(x)] ^= 1;
    for (int j : used) for (int x : {P.ends[j].first, P.ends[j].second}) if (x >= 0) odd[x] ^= 1;
    vector<uint64_t> T; for (auto [x, o] : odd) if (o) T.push_back(x);
    return T;
  }
  static string list(const vector<int>& f) { string s = " " + to_string(f.size()); for (int j : f) s += " " + to_string(j); return s; }

  // The witness that does best against the faults met; among equals the latest one.
  const vector<int>& champion(const vector<vector<int>>& seen, ll& best) const {
    size_t at = 0; best = INT64_MIN;
    for (size_t i = 0; i < pool.size(); ++i) {
      ll x = 0; for (size_t k = 0; k < seen.size(); ++k) x = k ? min(x, value(seen[k], pool[i])) : value(seen[k], pool[i]);
      if (x >= best) best = x, at = i;
    }
    return pool[at];
  }
  // Look one step ahead: what one or two witnesses reach if these mechanisms are decided. 1 means that a leaf suffices.
  ll promise(const vector<int>& used, const vector<int>& unused, vector<vector<int>> seen) {
    auto in = [](const vector<int>& f, int j) { return binary_search(f.begin(), f.end(), j); };
    erase_if(seen, [&](const vector<int>& f) { return any_of(used.begin(), used.end(), [&](int j) { return !in(f, j); }) || any_of(unused.begin(), unused.end(), [&](int j) { return in(f, j); }); });
    const auto T = rest(used);
    vector<int> fixed = used; fixed.insert(fixed.end(), unused.begin(), unused.end());
    ll top = INT64_MIN;
    for (int tries = 0; tries < 2; ++tries) {
      ll best; const auto W = champion(seen, best);
      if (tries && best <= top) break;
      ll x = -total(W, hi); for (int j : used) x += in(W, j) ? hi[j] : lo[j];
      L.set(W, hi); L.fill(fixed, big);
      auto F = L.lightest(T); bool none = false;
      for (int j : F) if (find(fixed.begin(), fixed.end(), j) != fixed.end()) none = true; else x += in(W, j) ? hi[j] : lo[j];
      L.set(fixed, lo); L.set(W, lo);
      if (none || x > 0) return 1;
      top = max(top, x);
      F.insert(F.end(), used.begin(), used.end()); sort(F.begin(), F.end());
      seen.push_back(F);
    }
    return top;
  }

  bool go(vector<int>& used, vector<int>& unused) {
    if (++nodes > limit) return false;
    const auto T = rest(used);
    vector<int> fixed = used; fixed.insert(fixed.end(), unused.begin(), unused.end());
    vector<vector<int>> seen;     // faults of the other class met in this branch
    ll reached = INT64_MIN;
    for (int tries = 0; tries < 16; ++tries) {
      ll best; const auto W = champion(seen, best);
      if (!seen.empty() && best <= 0) break;
      ll have = -total(W, hi); for (int j : used) have += binary_search(W.begin(), W.end(), j) ? hi[j] : lo[j];
      L.set(W, hi); L.fill(fixed, big);
      auto F = L.lightest(T); bool none = false; ll x = have;
      for (int j : F) if (find(fixed.begin(), fixed.end(), j) != fixed.end()) none = true; else x += binary_search(W.begin(), W.end(), j) ? hi[j] : lo[j];
      bool closed = false;
      if (none || x > 0) {
        auto p = L.pack(T);
        if (p.value + have > 0) { closed = true; gap = min(gap, p.value + have); ++leaves; text += "w" + list(W) + "\no" + p.text + "\n"; }
      }
      L.set(fixed, lo); L.set(W, lo);
      if (closed) return true;
      if (none || x > 0) return tied;       // lost by rounding
      reached = max(reached, x);
      F.insert(F.end(), used.begin(), used.end()); sort(F.begin(), F.end());
      H.set(F, lo); auto R = H.lightest(own); H.set(F, hi);
      const ll v = value(F, R);
      if (v < 0) { counter = F; return false; }
      if (!v) tied = true;                  // the decision does not hold, but go on: it may fail strictly elsewhere
      if (find(pool.begin(), pool.end(), R) == pool.end()) pool.push_back(R);
      seen.push_back(F);
    }
    // Branch where the faults met differ, preferably in the middle and on a mechanism with a wide interval.
    auto choose = [&](const vector<vector<int>>& faults) {
      map<int, ll> count; for (auto& f : faults) for (int j : f) ++count[j];
      vector<pair<ll, int>> order;
      for (auto [i, c] : count) {
        ll x = min(c, ll(faults.size()) - c) * (hi[i] - lo[i] + 1);
        if (x > 0 && P.ends[i].second >= 0 && find(fixed.begin(), fixed.end(), i) == fixed.end()) order.push_back({-x, i});
      }
      sort(order.begin(), order.end());
      if (order.empty()) return -1;
      int j = order[0].second; double top = -1;
      // Among the first `look` prefer the one that brings both sides closest to a proof.
      if (look > 1 && order.size() > 1) for (int i = 0; i < min<int>(look, order.size()); ++i) {
        const int c = order[i].second; double gain[2];
        for (int side : {0, 1}) {
          auto& into = side ? unused : used;
          into.push_back(c); gain[side] = max(1.0, double(promise(used, unused, seen) - reached)); into.pop_back();
        }
        if (double x = gain[0] * gain[1]; x > top) top = x, j = c;
      }
      return j;
    };
    int j = choose(seen); if (j < 0) j = choose(pool);
    if (j < 0 && tied && !seen.empty())
      for (int i : seen.back()) if (hi[i] > lo[i] && P.ends[i].second >= 0 && find(fixed.begin(), fixed.end(), i) == fixed.end()) { j = i; break; }
    if (j < 0) return tied;
    used.push_back(j); bool ok = go(used, unused); used.pop_back(); if (!ok) return false;
    unused.push_back(j); ok = go(used, unused); unused.pop_back(); if (!ok) return false;
    text += "b " + to_string(j) + "\n";
    return true;
  }

 public:
  vector<int> counter;            // a fault that is lighter at its corner than every fault of the predicted class, if one was met
  bool tied = false;              // a fault was met that is as light at its corner as the lightest of the predicted class
  ll gap = INT64_MAX; int leaves = 0;
  Brancher(const Problem& P, const vector<ll>& lo, const vector<ll>& hi, Decoder& L, Decoder& H, vector<uint64_t> own, vector<uint64_t> other, int limit, int look)
    : P(P), lo(lo), hi(hi), L(L), H(H), own(own), other(other), limit(limit), look(look), big(min((1LL << 27) * P.unit, accumulate(hi.begin(), hi.end(), 0LL))) {}
  // The lines of a certificate that the prediction is right in the whole box, or nothing.
  string run(const vector<int>& start) {
    pool = {start, L.lightest(own), H.lightest(own)};
    vector<int> a, b;
    if (!go(a, b) || tied) return "";
    return leaves == 1 ? text : "branch " + to_string(gap) + "\n" + text;
  }
};

static int robust(char** argv, int nodes, int look) {
  Problem P(argv[2]); const Problem U(argv[4]);
  if (U.ends != P.ends) die("the two models differ in their mechanisms");
  P.fit(U.w);
  const auto &lo = P.w, &hi = U.w;
  vector<ll> mid(P.n);
  for (int j = 0; j < P.n; ++j) { if (lo[j] > hi[j]) die("bad upper weight"); mid[j] = (lo[j] + hi[j]) / 4 * 2; }
  Decoder L(P, lo), H(P, hi), C(P, mid);
  ofstream out(argv[5], ios::binary); out << P.twistLine();
  auto sum = total;
  auto fault = [&](char key, const vector<int>& f) { out << key << ' ' << f.size(); for (int j : f) out << ' ' << j; out << '\n'; };
  Shots S(argv[3]); Clock clock(argv[5]);
  for (int i = 0; S.next(); ++i, clock.lap()) {
    out << "shot " << i << "\n";
    const auto own = P.events(S.fired, S.pred), other = P.events(S.fired, 1 - S.pred);
    const auto f = C.lightest(own), g = C.lightest(other);
    const bool agrees = sum(f, mid) <= sum(g, mid);         // else try to prove the other class
    const auto &mine = agrees ? own : other, &rival = agrees ? other : own;
    auto e = agrees ? f : g;
    bool proven = false;
    for (int tries = 0; tries < 4 && !proven; ++tries) {
      L.set(e, hi);
      auto p = L.pack(rival);
      proven = p.value > sum(e, hi);
      auto better = proven ? e : L.lightest(mine);          // a lighter candidate at the corner that defeats this one
      L.set(e, lo);
      if (proven) { fault(agrees ? 'w' : 'c', e); out << (agrees ? "o" : "a") << p.text << "\n"; }
      else if (better == e) break;
      else e = better;
    }
    if (proven) continue;
    // Is there a model in the box where the prediction is wrong?
    vector<vector<int>> against = {agrees ? g : e};
    if (agrees) { L.set(e, hi); against.push_back(L.lightest(other)); L.set(e, lo); }
    bool refuted = false;
    auto refute = [&](const vector<int>& x) {
      H.set(x, lo); auto p = H.pack(own); H.set(x, hi);
      if (p.value > sum(x, lo)) { fault('c', x); out << "a" << p.text << "\n"; refuted = true; }
    };
    for (auto& x : against) if (!refuted) refute(x);
    if (refuted || nodes <= 0) continue;
    Brancher B(P, lo, hi, L, H, own, other, nodes, look);
    out << B.run(agrees ? e : f);
    if (!B.counter.empty()) refute(B.counter);
  }
  return 0;
}

// Models p * A + q * B along the path, each with its decoder; `unit` differs between them.
class Models {
  const Problem &A, &B;
  struct Model { Problem P; Decoder D; explicit Model(const Problem& Q) : P(Q), D(P, P.w) {} };
  map<pair<ll, ll>, unique_ptr<Model>> all;
 public:
  Models(const Problem& A, const Problem& B) : A(A), B(B) {}
  void trim() { if (all.size() > 200) all.clear(); }
  Model& at(ll p, ll q) {
    auto& m = all[{p, q}];
    if (!m) {
      Problem P = A; P.unit = 1;
      for (int j = 0; j < P.n; ++j) P.w[j] = p * A.w[j] + q * B.w[j];
      P.fit(P.w); m = make_unique<Model>(P);
    }
    return *m;
  }
};

static int path(char** argv) {
  const Problem A(argv[2]), B(argv[4]);
  if (A.ends != B.ends) die("the two models differ in their mechanisms");
  const ll slack = stoll(argv[6]); const int DEPTH = 60;
  Models models(A, B);
  ofstream out(argv[5], ios::binary); out << A.twistLine();
  Shots S(argv[3]);
  auto list = [](const vector<int>& f) { string s = " " + to_string(f.size()); for (int j : f) s += " " + to_string(j); return s; };
  for (int i = 0; S.next(); ++i) {
    out << "shot " << i << "\n"; models.trim();
    const auto own = A.events(S.fired, S.pred), other = A.events(S.fired, 1 - S.pred);
    typedef pair<ll, ll> Point;
    auto cost = [&](const vector<int>& f, Point x) { ll s = 0; for (int j : f) s += x.first * A.w[j] + x.second * B.w[j] + (x.first + x.second) * slack; return s; };
    struct End { vector<int> best; Packing rival; };
    map<Point, End> ends;             // lightest fault of the predicted class, and packing against the other one
    auto end = [&](Point x) -> End& {
      auto it = ends.find(x); if (it != ends.end()) return it->second;
      auto& D = models.at(x.first, x.second).D;
      return ends.emplace(x, End{D.lightest(own), D.pack(other)}).first->second;
    };
    string proof, refuted; bool lost = false;
    // A point where the prediction loses ends the search; one where it only fails to win leaves the shot open.
    auto fails = [&](Point x) {
      auto& e = end(x); if (cost(e.best, x) < e.rival.value) return false;
      lost = true;
      auto& D = models.at(x.first, x.second).D;
      auto f = D.lightest(other); auto p = D.pack(own);
      if (cost(f, x) < p.value) refuted = "at " + to_string(x.first) + " " + to_string(x.second) + "\nc" + list(f) + "\na" + p.text + "\n";
      return true;
    };
    auto go = [&](auto& self, Point l, Point r, int depth) -> void {
      auto &a = end(l), &b = end(r);
      for (auto* W : {&a.best, &b.best}) if (cost(*W, l) < a.rival.value && cost(*W, r) < b.rival.value) {
        proof += "w" + list(*W) + "\nl" + a.rival.text + "\nr" + b.rival.text + "\n"; return;
      }
      Point m = {l.first + r.first, l.second + r.second};
      if (depth == DEPTH) { lost = true; return; }
      if (fails(m)) return;
      // A fault that is lightest in the middle may win at both ends.
      auto& c = end(m).best;
      if (cost(c, l) < a.rival.value && cost(c, r) < b.rival.value) { proof += "w" + list(c) + "\nl" + a.rival.text + "\nr" + b.rival.text + "\n"; return; }
      self(self, l, m, depth + 1); if (lost) return;
      self(self, m, r, depth + 1); if (lost) return;
      proof += "s\n";
    };
    if (!fails({1, 0}) && !fails({0, 1})) go(go, {1, 0}, {0, 1}, 0);
    out << (lost ? refuted : proof);
  }
  return 0;
}

// Best mix against the columns `a` (one per fault, one entry per generator): x >= 0 with sum 1 that maximises the smallest entry of
// sum x_i a_i, and the weights `y` of the generators that show it. A matrix game, solved by the simplex method on the dual side.
struct Game { double value; vector<double> x, y; };
static Game solve(const vector<vector<ll>>& a, const vector<char>& point) {
  const int n = a.size(), K = point.size();
  typedef long double R;
  // An entry counts if it is positive for a point and if it is not negative for a direction.
  auto entry = [&](int i, int g) { return R(a[i][g]) + (point[g] ? 0 : 0.5L); };
  R top = 1; for (int i = 0; i < n; ++i) for (int g = 0; g < K; ++g) top = max(top, fabsl(entry(i, g)));
  // maximise sum z with sum_g z_g (entry / top + 2) <= 1 for every i; rows are the faults
  vector<vector<R>> t(n + 1, vector<R>(K + n + 1, 0)); vector<int> basis(n);
  for (int i = 0; i < n; ++i) { for (int g = 0; g < K; ++g) t[i][g] = entry(i, g) / top + 2; t[i][K + i] = 1; t[i][K + n] = 1; basis[i] = K + i; }
  for (int g = 0; g < K; ++g) t[n][g] = -1;
  for (int step = 0; step < 2000; ++step) {
    int c = -1; for (int j = 0; j < K + n; ++j) if (t[n][j] < -1e-13L) { c = j; break; }
    if (c < 0) break;
    int r = -1;
    for (int i = 0; i < n; ++i) if (t[i][c] > 1e-13L) {
      R d = r < 0 ? -1 : t[i][K + n] / t[i][c] - t[r][K + n] / t[r][c];
      if (d < 0 || (d == 0 && basis[i] < basis[r])) r = i;
    }
    if (r < 0) break;
    R p = t[r][c]; for (R& v : t[r]) v /= p;
    for (int i = 0; i <= n; ++i) if (i != r && t[i][c] != 0) { R f = t[i][c]; for (int j = 0; j <= K + n; ++j) t[i][j] -= f * t[r][j]; }
    basis[r] = c;
  }
  Game res{double((1 / t[n][K + n] - 2) * top), vector<double>(n, 0), vector<double>(K, 0)};
  for (int i = 0; i < n; ++i) { res.x[i] = max<R>(0, t[n][K + i] / t[n][K + n]); if (basis[i] < K) res.y[basis[i]] = t[i][K + n] / t[n][K + n]; }
  return res;
}

// Search for a certificate over the set that models generate (docs/FORMAT.md, "Verdicts for a set of models").
class Spanner {
  const vector<unique_ptr<Problem>>& G; const vector<char>& point; vector<unique_ptr<Decoder>>& D;
  const Problem& P; const int K, limit;
  const vector<uint64_t> own, other;
  vector<vector<int>> pool;       // faults of the predicted class found so far
  int nodes = 0;
  string text;
  vector<vector<int>> suspects;   // faults of the other class met so far

  static string list(const vector<int>& f) { string s = " " + to_string(f.size()); for (int j : f) s += " " + to_string(j); return s; }
  static vector<uint64_t> rest(const Problem& P, const vector<uint64_t>& from, const vector<int>& used) {
    map<int, int> odd; for (auto x : from) odd[int(x)] ^= 1;
    for (int j : used) for (int x : {P.ends[j].first, P.ends[j].second}) if (x >= 0) odd[x] ^= 1;
    vector<uint64_t> T; for (auto [x, o] : odd) if (o) T.push_back(x);
    return T;
  }
  void suspect(const vector<int>& f) { if (find(suspects.begin(), suspects.end(), f) == suspects.end()) suspects.push_back(f); }
  void add(vector<int> f) { if (find(pool.begin(), pool.end(), f) == pool.end()) pool.push_back(move(f)); }

  // Whole multiplicities near x that beat the bounds for every generator, as text; empty if none is found.
  string mix(const vector<double>& x, const vector<vector<ll>>& a) const {
    for (ll N : {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 30, 50, 100, 1000, 10000, 1000000}) {
      vector<ll> c(x.size()); ll sum = 0, count = 0;
      for (size_t i = 0; i < x.size(); ++i) { c[i] = llround(x[i] * N); sum += c[i]; count += c[i] > 0; }
      bool ok = sum > 0;
      for (int g = 0; g < K && ok; ++g) { __int128 v = 0; for (size_t i = 0; i < x.size(); ++i) v += __int128(c[i]) * a[i][g]; ok = point[g] ? v > 0 : v >= 0; }
      if (!ok) continue;
      string s = " " + to_string(count);
      for (size_t i = 0; i < x.size(); ++i) if (c[i]) s += " " + to_string(c[i]) + list(pool[i]);
      mixes += count > 1;
      return s;
    }
    return "";
  }

  // The model sum c_g * g: does some fault of the other class win there? Adds the lightest fault of the predicted class to the pool.
  // 1: refuted, 0: the predicted class wins, -1: neither can be shown.
  int probe(const vector<ll>& c) {
    vector<ll> w(P.n, 0); int only = -1, used = 0;
    for (int g = 0; g < K; ++g) if (c[g]) { ++used; only = g; for (int j = 0; j < P.n; ++j) w[j] += c[g] * G[g]->w[j]; }
    unique_ptr<Problem> Q; unique_ptr<Decoder> E; Decoder* d = D[only].get();
    if (used > 1) { Q = make_unique<Problem>(P); Q->unit = 1; Q->w = w; Q->fit(w); E = make_unique<Decoder>(*Q, w); d = E.get(); }
    auto W = d->lightest(own), F = d->lightest(other);
    ll x = total(F, w) - total(W, w); add(W); suspect(F);
    if (x > 0) return 0;
    if (!any_of(c.begin(), c.end(), [&](const ll& v) { return v > 0 && point[&v - &c[0]]; })) return 0;
    auto p = d->pack(own);
    if (p.value <= total(F, w)) return -1;
    refuted = "at"; for (ll v : c) refuted += " " + to_string(v);
    refuted += "\nc" + list(F) + "\nm 1 1" + list(F) + "\ng\no" + p.text + "\n";
    return 1;
  }

  // Whole weights of the generators near y, with a point among them.
  vector<ll> share(const vector<double>& y, double scale) const {
    double top = *max_element(y.begin(), y.end()); vector<ll> c(K);
    for (int g = 0; g < K; ++g) c[g] = llround(y[g] / top * scale);
    if (none_of(c.begin(), c.end(), [&](ll& v) { return v > 0 && point[&v - &c[0]]; })) c[find(point.begin(), point.end(), 1) - point.begin()] = 1;
    return c;
  }
  // Look for a model of the set at which F is strictly lighter than the whole predicted class.
  void hunt(const vector<int>& F) {
    for (int tries = 0; tries < 30 && refuted.empty(); ++tries) {
      vector<vector<ll>> a;
      for (auto& W : pool) { a.push_back({}); for (int g = 0; g < K; ++g) a.back().push_back(total(F, G[g]->w) - total(W, G[g]->w)); }
      auto s = solve(a, vector<char>(K, 1));
      if (s.value >= 0) return;
      size_t before = pool.size();
      for (double scale : {1e3, 1e6}) if (refuted.empty() && pool.size() == before) probe(share(s.y, scale));
      if (pool.size() == before) return;
    }
  }

  bool go(vector<int>& used, vector<int>& unused) {
    if (++nodes > limit) return false;
    vector<int> fixed = used; fixed.insert(fixed.end(), unused.begin(), unused.end());
    const auto T = rest(P, other, used);
    vector<ll> bound(K); vector<string> packs(K); vector<vector<int>> rivals;
    for (int g = 0; g < K; ++g) {
      const auto& w = G[g]->w;
      D[g]->fill(fixed, min((1LL << 27) * G[g]->unit, accumulate(w.begin(), w.end(), 0LL)));
      auto F = D[g]->lightest(T); auto p = D[g]->pack(T);
      D[g]->set(fixed, w);
      bound[g] = total(used, w) + p.value; packs[g] = p.text;
      if (none_of(F.begin(), F.end(), [&](int j) { return find(fixed.begin(), fixed.end(), j) != fixed.end(); })) {
        F.insert(F.end(), used.begin(), used.end()); sort(F.begin(), F.end()); rivals.push_back(F); suspect(F);
      }
    }
    for (int tries = 0; tries < 60; ++tries) {
      vector<vector<ll>> a;
      for (auto& W : pool) { a.push_back({}); for (int g = 0; g < K; ++g) a.back().push_back(bound[g] - total(W, G[g]->w)); }
      auto s = solve(a, point);
      if (s.value > 0) if (auto m = mix(s.x, a); !m.empty()) {
        text += "m" + m + "\n"; for (auto& p : packs) text += "g\no" + p + "\n";
        ++leaves; return true;
      }
      size_t before = pool.size();
      if (probe(share(s.y, 1000)) != 0) return false;
      if (pool.size() == before) break;
    }
    auto choose = [&](const vector<vector<int>>& faults) {
      map<int, ll> count; for (auto& f : faults) for (int j : f) ++count[j];
      int j = -1; double most = 0;
      for (auto [i, c] : count) {
        double least = 1e300, high = 0;
        for (auto& g : G) { double r = double(g->w[i]); least = min(least, r); high = max(high, r); }
        double x = min(c, ll(faults.size()) - c) * (high - least + 1);
        if (x > most && P.ends[i].second >= 0 && find(fixed.begin(), fixed.end(), i) == fixed.end()) most = x, j = i;
      }
      return j;
    };
    int j = choose(rivals); if (j < 0) j = choose(pool);
    if (j < 0) return false;
    used.push_back(j); bool ok = go(used, unused); used.pop_back(); if (!ok) return false;
    unused.push_back(j); ok = go(used, unused); unused.pop_back(); if (!ok) return false;
    text += "b " + to_string(j) + "\n";
    return true;
  }

 public:
  string refuted; int leaves = 0; mutable int mixes = 0;
  Spanner(const vector<unique_ptr<Problem>>& G, const vector<char>& point, vector<unique_ptr<Decoder>>& D, vector<uint64_t> own, vector<uint64_t> other, int limit)
    : G(G), point(point), D(D), P(*G[0]), K(G.size()), limit(limit), own(own), other(other) {}
  string run() {
    bool open = false;
    for (int g = 0; g < K && refuted.empty(); ++g) { vector<ll> c(K, 0); c[g] = 1; open |= probe(c) != 0; }
    vector<int> a, b;
    if (refuted.empty() && go(a, b) && !open) return text;
    for (size_t i = 0; i < suspects.size() && i < 50 && refuted.empty(); ++i) hunt(vector<int>(suspects[i]));
    return refuted;
  }
};

static int spanned(char** argv) {
  const Problem M(argv[2]); vector<unique_ptr<Problem>> G; vector<char> point; vector<unique_ptr<Decoder>> D;
  ifstream f(argv[4]);
  for (string kind, file; f >> kind >> file;) {
    if (kind != "point" && kind != "direction") die("bad list of models");
    G.push_back(make_unique<Problem>(file.c_str())); point.push_back(kind == "point");
    if (G.back()->ends != M.ends) die("the models differ in their mechanisms");
    D.push_back(make_unique<Decoder>(*G.back(), G.back()->w));
  }
  if (!count(point.begin(), point.end(), 1)) die("at least one point is needed");
  ofstream out(argv[5], ios::binary); out << M.twistLine();
  Shots S(argv[3]); Clock clock(argv[5]);
  for (int i = 0; S.next(); ++i, clock.lap()) out << "shot " << i << "\n" << Spanner(G, point, D, M.events(S.fired, S.pred), M.events(S.fired, 1 - S.pred), atoi(argv[6])).run();
  return 0;
}

static int run(int argc, char** argv) {
  if (argc == 7 && argv[1] == string("span")) return spanned(argv);
  if (argc == 7 && argv[1] == string("path")) return path(argv);
  if ((argc == 7 || argc == 8) && argv[1] == string("robust")) return robust(argv, atoi(argv[6]), argc == 8 ? atoi(argv[7]) : 8);
  if (argc != 6) die("usage: pm_duals DEM SHOTS CLASSES OUT STATS | robust LOWER SHOTS UPPER OUT [NODES] | path A SHOTS B OUT E | span DEM SHOTS LIST OUT NODES");
  if (argv[1] == string("robust")) return robust(argv, 0, 0);
  const Problem P(argv[1]); Decoder D(P, P.w);
  Shots S(argv[2]); ifstream classes(argv[3]);
  ofstream out(argv[4], ios::binary), stats(argv[5]);
  stats << "decode_ns,write_ns,value,sets\n";
  out << P.twistLine();
  for (int cls; S.next();) {
    if (!(classes >> cls)) die("missing class");
    auto p = D.pack(P.events(S.fired, cls));
    out << "o" << p.text << "\n";
    stats << p.decode << ',' << p.write << ',' << p.value << ',' << p.sets << "\n";
  }
  return 0;
}

int main(int argc, char** argv) {
  try { return run(argc, argv); } catch (const exception& e) { die(string("both classes must be able to explain every syndrome: ") + e.what()); }
}
