// Packings from PyMatching's own dual solution (sparse blossom, unmodified sources of version 2.4.0).
//
//   pm_duals DEM SHOTS CLASSES OUT STATS
//   pm_duals robust LOWER SHOTS UPPER OUT
//   pm_duals path A SHOTS B OUT E
//
// First form: CLASSES has one line per shot, the class (0 or 1) to bound from below. OUT gets one packing per shot. Second form: OUT
// gets the shots of a certificate for the box between two models with the same mechanisms (docs/FORMAT.md), found as in certify.cpp. Third form: the same for all
// models a * A + b * B, whose weights are rounded down by at most E units.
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
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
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

static int robust(char** argv) {
  Problem P(argv[2]); const Problem U(argv[4]);
  if (U.ends != P.ends) die("the two models differ in their mechanisms");
  P.fit(U.w);
  const auto &lo = P.w, &hi = U.w;
  vector<ll> mid(P.n);
  for (int j = 0; j < P.n; ++j) { if (lo[j] > hi[j]) die("bad upper weight"); mid[j] = (lo[j] + hi[j]) / 4 * 2; }
  Decoder L(P, lo), H(P, hi), C(P, mid);
  ofstream out(argv[5], ios::binary); out << P.twistLine();
  auto sum = [](const vector<int>& f, const vector<ll>& w) { ll x = 0; for (int j : f) x += w[j]; return x; };
  auto fault = [&](char key, const vector<int>& f) { out << key << ' ' << f.size(); for (int j : f) out << ' ' << j; out << '\n'; };
  Shots S(argv[3]);
  for (int i = 0; S.next(); ++i) {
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
    for (auto& x : against) {
      H.set(x, lo); auto p = H.pack(own); H.set(x, hi);
      if (p.value > sum(x, lo)) { fault('c', x); out << "a" << p.text << "\n"; break; }
    }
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

int main(int argc, char** argv) {
  if (argc == 7 && argv[1] == string("path")) return path(argv);
  if (argc != 6) die("usage: pm_duals DEM SHOTS CLASSES OUT STATS | robust LOWER SHOTS UPPER OUT | path A SHOTS B OUT E");
  if (argv[1] == string("robust")) return robust(argv);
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
}
