// Untrusted certificate generator for matchable error models with one observable.
//
//   certify DEM SHOTS WITNESSES|- DEM_SHA SHOTS_SHA CERT STATS [--sparse|--tree] [--faults FILE] [--upper DEM UPPER_SHA]
//
// 1. Boundary splitting: find a set of detectors whose rows, added to L, make every mechanism touch at
//    most two rows of [H ; L'] (the "twist"). L' then behaves like one more detector.
// 2. For each class, a minimum-weight T-join by minimum-weight perfect matching on shortest-path
//    distances (blossom algorithm, dense O(n^3)). All duals grow from zero, so they stay non-negative.
// 3. Each dual ("moat") is turned into nested T-cuts of the graph: an optimal laminar parity packing.
//
// With --upper, DEM gives the lower and the other model the upper weights, and the certificate is one for robust verdicts: the fault
// of one class with its weights at one end of the intervals, everything else at the other end, is lighter than the other class.
//
// Nothing here has to be believed: qeccheck re-checks every number. All arithmetic is on integers.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <queue>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
typedef int64_t ll;
static const ll INF = INT64_MAX / 4;

[[noreturn]] static void die(const string& s) { cerr << "certify: " << s << "\n"; exit(2); }

// ---------------------------------------------------------------- matching with duals

struct Blossom {  // maximum-weight matching; vertices 1..n, blossoms n+1..nx
  struct E { int u, v; ll w; };
  int n = 0, nx = 0, stamp = 0;
  vector<vector<E>> g;
  vector<vector<int>> from, flower;
  vector<ll> lab;
  vector<int> match, slack, st, pa, S, vis;
  queue<int> q;

  // Vertex Z is the boundary: anything may be matched to it, at distance bd[u], and it never grows.
  int Z = 0;
  vector<ll> bd;  // in the units of lab
  ll bslk(int u) const { return bd[u] >= INF ? INF : bd[u] - (BIG - lab[u]); }
  void toBoundary(int u) {
    for (int x = st[u]; ; x = from[x][u]) { g[x][Z] = {u, Z, 1}; if (x <= n) break; }
    augment(st[u], Z);
  }
  ll slk(const E& e) const { return lab[e.u] + lab[e.v] - g[e.u][e.v].w * 2; }
  void upd(int u, int x) { if (!slack[x] || slk(g[u][x]) < slk(g[slack[x]][x])) slack[x] = u; }
  void setSlack(int x) {
    slack[x] = 0;
    for (int u = 1; u <= n; ++u) if (g[u][x].w > 0 && st[u] != x && S[st[u]] == 0) upd(u, x);
  }
  void push(int x) { if (x <= n) q.push(x); else for (int y : flower[x]) push(y); }
  void setSt(int x, int b) { st[x] = b; if (x > n) for (int y : flower[x]) setSt(y, b); }
  int rot(int b, int xr) {
    int pr = find(flower[b].begin(), flower[b].end(), xr) - flower[b].begin();
    if (pr % 2) { reverse(flower[b].begin() + 1, flower[b].end()); return (int)flower[b].size() - pr; }
    return pr;
  }
  void setMatch(int u, int v) {
    match[u] = g[u][v].v;
    if (u <= n) return;
    E e = g[u][v];
    int xr = from[u][e.u], pr = rot(u, xr);
    for (int i = 0; i < pr; ++i) setMatch(flower[u][i], flower[u][i ^ 1]);
    setMatch(xr, v);
    rotate(flower[u].begin(), flower[u].begin() + pr, flower[u].end());
  }
  void augment(int u, int v) {
    for (;;) {
      int xnv = st[match[u]];
      setMatch(u, v);
      if (!xnv) return;
      setMatch(xnv, st[pa[xnv]]);
      u = st[pa[xnv]]; v = xnv;
    }
  }
  int lca(int u, int v) {
    for (++stamp; u || v; swap(u, v)) {
      if (!u) continue;
      if (vis[u] == stamp) return u;
      vis[u] = stamp;
      u = st[match[u]];
      if (u) u = st[pa[u]];
    }
    return 0;
  }
  void add(int u, int l, int v) {
    int b = n + 1;
    while (b <= nx && st[b]) ++b;
    if (b > nx) ++nx;
    lab[b] = 0; S[b] = 0; match[b] = match[l];
    flower[b] = {l};
    for (int x = u, y; x != l; x = st[pa[y]]) { flower[b].push_back(x); flower[b].push_back(y = st[match[x]]); push(y); }
    reverse(flower[b].begin() + 1, flower[b].end());
    for (int x = v, y; x != l; x = st[pa[y]]) { flower[b].push_back(x); flower[b].push_back(y = st[match[x]]); push(y); }
    setSt(b, b);
    for (int x = 1; x <= nx; ++x) g[b][x].w = g[x][b].w = 0;
    for (int x = 1; x <= n; ++x) from[b][x] = 0;
    for (int xs : flower[b]) {
      for (int x = 1; x <= nx; ++x)
        if (g[b][x].w == 0 || slk(g[xs][x]) < slk(g[b][x])) { g[b][x] = g[xs][x]; g[x][b] = g[x][xs]; }
      for (int x = 1; x <= n; ++x) if (from[xs][x]) from[b][x] = xs;
    }
    setSlack(b);
  }
  void expand(int b) {
    for (int x : flower[b]) setSt(x, x);
    int xr = from[b][g[b][pa[b]].u], pr = rot(b, xr);
    for (int i = 0; i < pr; i += 2) {
      int xs = flower[b][i], xn = flower[b][i + 1];
      pa[xs] = g[xn][xs].u; S[xs] = 1; S[xn] = 0; slack[xs] = 0; setSlack(xn); push(xn);
    }
    S[xr] = 1; pa[xr] = pa[b];
    for (size_t i = pr + 1; i < flower[b].size(); ++i) { int xs = flower[b][i]; S[xs] = -1; setSlack(xs); }
    st[b] = 0;
  }
  bool found(const E& e) {
    int u = st[e.u], v = st[e.v];
    if (S[v] == -1 && match[v] == Z) { augment(u, v); augment(v, u); return true; }
    if (S[v] == -1) {
      pa[v] = e.u; S[v] = 1;
      int nu = st[match[v]];
      slack[v] = slack[nu] = 0; S[nu] = 0; push(nu);
    } else if (S[v] == 0) {
      int l = lca(u, v);
      if (!l) { augment(u, v); augment(v, u); return true; }
      add(u, l, v);
    }
    return false;
  }
  bool phase() {
    fill(S.begin(), S.begin() + nx + 1, -1);
    fill(slack.begin(), slack.begin() + nx + 1, 0);
    q = queue<int>();
    for (int x = 1; x <= nx; ++x) if (st[x] == x && !match[x]) { pa[x] = 0; S[x] = 0; push(x); }
    if (q.empty()) return false;
    for (;;) {
      while (!q.empty()) {
        int u = q.front(); q.pop();
        if (S[st[u]] == 1) continue;
        if (bslk(u) == 0) { toBoundary(u); return true; }
        for (int v = 1; v <= n; ++v)
          if (g[u][v].w > 0 && st[u] != st[v]) {
            if (slk(g[u][v]) == 0) { E e = g[u][v]; if (found(e)) return true; }
            else upd(u, st[v]);
          }
      }
      ll d = INF;
      for (int b = n + 1; b <= nx; ++b) if (st[b] == b && S[b] == 1) d = min(d, lab[b] / 2);
      for (int x = 1; x <= nx; ++x) if (st[x] == x && slack[x]) {
        if (S[x] == -1) d = min(d, slk(g[slack[x]][x]));
        else if (S[x] == 0) d = min(d, slk(g[slack[x]][x]) / 2);
      }
      for (int u = 1; u <= n; ++u) if (S[st[u]] == 0) d = min(d, bslk(u));
      if (d >= INF) return false;
      for (int u = 1; u <= n; ++u) {
        if (S[st[u]] == 0) { if (lab[u] <= d) return false; lab[u] -= d; }
        else if (S[st[u]] == 1) lab[u] += d;
      }
      for (int b = n + 1; b <= nx; ++b) if (st[b] == b) {
        if (S[b] == 0) lab[b] += d * 2; else if (S[b] == 1) lab[b] -= d * 2;
      }
      for (int u = 1; u <= n; ++u) if (S[st[u]] == 0 && bslk(u) == 0) { toBoundary(u); return true; }
      q = queue<int>();
      for (int x = 1; x <= nx; ++x)
        if (st[x] == x && slack[x] && st[slack[x]] != x && slk(g[slack[x]][x]) == 0) {
          E e = g[slack[x]][x]; if (found(e)) return true;
        }
      for (int b = n + 1; b <= nx; ++b) if (st[b] == b && S[b] == 1 && lab[b] == 0) expand(b);
    }
  }
  // d[i][j]: distances (halved units), b[i]: distance to the boundary in full units; INF if unreachable.
  // Returns false if some vertex can be matched neither to another one nor to the boundary.
  static constexpr ll BIG = ll(1) << 45;
  bool solve(const vector<vector<ll>>& d, const vector<ll>& b) {
    n = nx = d.size();
    int N = 2 * n + 3;
    if ((int)g.size() < N) {
      g.assign(N, vector<E>(N)); from.assign(N, vector<int>(N));
      flower.assign(N, {}); lab.assign(N, 0); stamp = 0;
      for (auto* a : {&match, &slack, &st, &pa, &S, &vis}) a->assign(N, 0);
    }
    for (int u = 0; u < (int)g.size(); ++u) { match[u] = slack[u] = pa[u] = 0; st[u] = u <= n ? u : 0; flower[u].clear(); lab[u] = 0; }
    for (int u = 0; u <= n; ++u) for (int v = 0; v <= n; ++v) {
      from[u][v] = (u == v && u) ? u : 0;
      g[u][v] = {u, v, (u && v && u != v && d[u-1][v-1] < INF) ? BIG - d[u-1][v-1] : 0};
    }
    for (int u = 1; u <= n; ++u) lab[u] = BIG;
    Z = (int)g.size() - 1; st[Z] = 0;
    bd.assign(n + 1, INF);
    for (int u = 1; u <= n; ++u) bd[u] = b[u - 1];
    while (phase()) {}
    for (int u = 1; u <= n; ++u) if (!match[u]) return false;
    return true;
  }
};

// ---------------------------------------------------------------- graph

struct Mech { vector<int> det; int obs; ll w; };
struct Graph {
  int V, b;                       // b: boundary node, which has no row
  vector<vector<array<ll, 3>>> adj;  // (to, weight, mechanism)
  vector<vector<ll>> dist;
  vector<vector<int>> pe, pv;     // predecessor mechanism and vertex
  vector<int> comp;
  const vector<ll>* weights = nullptr;  // replaces the weights of the edges if set
  void init(int v, int bb) { V = v; b = bb; adj.assign(V, {}); }
  void edge(int x, int y, ll w, int j) { if (x != y) { adj[x].push_back({y, w, j}); adj[y].push_back({x, w, j}); } }
  // Shortest paths from everywhere, or, if `all` is false, only the components.
  void close(bool all = true) {
    dist.assign(V, {}); pe.assign(V, {}); pv = pe; comp.assign(V, -1);
    for (int s = 0; s < V; ++s) if (all || comp[s] < 0) {
      from(s);
      if (comp[s] < 0) for (int x = 0; x < V; ++x) if (dist[s][x] < INF) comp[x] = s;
    }
  }
  void from(int s) {  // shortest paths from s
      auto& d = dist[s]; d.assign(V, INF); d[s] = 0; pe[s].assign(V, -1); pv[s].assign(V, -1);
      priority_queue<pair<ll, int>, vector<pair<ll, int>>, greater<>> q; q.push({0, s});
      while (!q.empty()) {
        auto [c, x] = q.top(); q.pop();
        if (c > d[x]) continue;
        for (auto& [y, w0, j] : adj[x]) if (ll w = weights ? (*weights)[j] : w0; c + w < d[y]) { d[y] = c + w; pe[s][y] = j; pv[s][y] = x; q.push({d[y], (int)y}); }
      }
  }
};

struct Cut { vector<int> set; ll y; };
struct Result { ll value = INF; vector<int> fault; vector<Cut> cuts; };

static Blossom bl;

// Optimal T-join and optimal T-cut packing. T must not contain b; the boundary absorbs any parity.
static Result solve(const Graph& G, const vector<int>& T, ll huge) {
  Result R;
  {  // a component without boundary and with odd |T| has no solution
    vector<int> cnt(G.V, 0);
    for (int t : T) cnt[G.comp[t]] ^= 1;
    cnt[G.comp[G.b]] = 0;
    for (int c = 0; c < G.V; ++c) if (cnt[c]) {
      Cut k; k.y = huge;
      for (int x = 0; x < G.V; ++x) if (G.comp[x] == c) k.set.push_back(x);
      R.cuts.push_back(k);
      return R;
    }
  }
  int n = T.size();
  if (!n) { R.value = 0; return R; }
  vector<vector<ll>> d(n, vector<ll>(n));
  for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) d[i][j] = G.dist[T[i]][T[j]] >= INF ? INF : G.dist[T[i]][T[j]] / 2;
  vector<ll> bd(n);
  for (int i = 0; i < n; ++i) bd[i] = G.dist[T[i]][G.b];
  if (!bl.solve(d, bd)) die("no perfect matching");
  R.value = 0;
  for (int i = 0; i < n; ++i) {
    int j = bl.match[i + 1] - 1;
    if (j < n && i > j) continue;
    int to = j < n ? T[j] : G.b;
    R.value += G.dist[T[i]][to];
    for (int x = to; x != T[i]; x = G.pv[T[i]][x]) R.fault.push_back(G.pe[T[i]][x]);
  }
  sort(R.fault.begin(), R.fault.end());
  vector<int> f;  // cancel repeats modulo 2
  for (int j : R.fault) { if (!f.empty() && f.back() == j) f.pop_back(); else f.push_back(j); }
  R.fault = f;

  vector<ll> below(n, 0);  // total moat radius around each terminal so far
  vector<ll> D(G.V);
  auto emit = [&](const vector<int>& S, ll y) {
    if (y < 0) die("negative dual");
    if (y > 0) {
      fill(D.begin(), D.end(), INF);
      for (int v : S) { auto& dv = G.dist[T[v]]; for (int x = 0; x < G.V; ++x) D[x] = min(D[x], dv[x] - below[v]); }
      vector<ll> th = {0};
      for (ll c : D) if (c > 0 && c < y) th.push_back(c);
      sort(th.begin(), th.end()); th.erase(unique(th.begin(), th.end()), th.end());
      th.push_back(y);
      for (size_t i = 0; i + 1 < th.size(); ++i) {
        Cut c; c.y = th[i + 1] - th[i];
        if (D[G.b] <= th[i]) die("moat reaches the boundary");
        for (int x = 0; x < G.V; ++x) if (D[x] <= th[i]) c.set.push_back(x);
        R.cuts.push_back(move(c));
      }
    }
    for (int v : S) below[v] += y;
  };
  // duals: singleton v has radius BIG - lab[v] minus the moats of all blossoms around it
  function<vector<int>(int, ll)> walk = [&](int x, ll outer) -> vector<int> {
    if (x <= n) { vector<int> S = {x - 1}; emit(S, Blossom::BIG - bl.lab[x] - outer); return S; }
    ll y = bl.lab[x] / 2;
    vector<int> S;
    for (int c : bl.flower[x]) { auto s = walk(c, outer + y); S.insert(S.end(), s.begin(), s.end()); }
    emit(S, y);
    return S;
  };
  for (int x = 1; x <= bl.nx; ++x) if (bl.st[x] == x) walk(x, 0);
  return R;
}

// ---------------------------------------------------------------- output

static string packing(vector<Cut> cs, int V, bool sparse, const vector<int>& twist, int obsRow) {
  sort(cs.begin(), cs.end(), [](const Cut& a, const Cut& b) { return a.set.size() > b.set.size(); });
  int c = cs.size();
  string out;
  auto num = [&](ll x) { out += ' '; out += to_string(x); };
  if (sparse) {
    out = "P"; num(c);
    for (auto& k : cs) {
      vector<char> in(V, 0);
      for (int x : k.set) in[x] ^= 1;
      if (in[obsRow]) for (int x : twist) in[x] ^= 1;
      vector<int> u; for (int x = 0; x < V; ++x) if (in[x]) u.push_back(x);
      num(k.y); num(u.size()); for (int x : u) num(x);
    }
    return out;
  }
  vector<int> owner(V, -1), parent(c);
  for (int i = 0; i < c; ++i) {
    parent[i] = owner[cs[i].set.at(0)];
    for (int x : cs[i].set) { if (owner[x] != parent[i]) die("family is not laminar"); owner[x] = i; }
  }
  vector<vector<int>> own(c);
  for (int x = 0; x < V; ++x) if (owner[x] >= 0) own[owner[x]].push_back(x);
  // postfix order, so that the checker can combine supports bottom-up
  vector<vector<int>> kids(c + 1);
  for (int i = 0; i < c; ++i) kids[parent[i] + 1].push_back(i);
  out = "T"; num(c);
  function<void(int)> post = [&](int i) {
    for (int j : kids[i + 1]) post(j);
    num(kids[i + 1].size()); num(cs[i].y); num(own[i].size()); for (int x : own[i]) num(x);
  };
  for (int r : kids[0]) post(r);
  return out;
}

// Follow the laminar family from a largest set inwards and take the path with the greatest total size.
// If it is long, write it as a chain, which the checker sweeps once; write everything else as a tree.
static string chained(vector<Cut> cs, int V, const vector<int>& twist, int obsRow) {
  sort(cs.begin(), cs.end(), [](const Cut& a, const Cut& b) { return a.set.size() > b.set.size(); });
  int c = cs.size();
  vector<int> owner(V, -1), parent(c), next(c, -1);
  for (int i = 0; i < c; ++i) { parent[i] = owner[cs[i].set.at(0)]; for (int x : cs[i].set) owner[x] = i; }
  vector<size_t> score(c);
  int top = -1;
  for (int i = c - 1; i >= 0; --i) {  // children come after their parent
    score[i] = cs[i].set.size() + (next[i] < 0 ? 0 : score[next[i]]);
    int& best = parent[i] < 0 ? top : next[parent[i]];
    if (best < 0 || score[i] > score[best]) best = i;
  }
  if (top < 0 || score[top] < (size_t)V) return packing(cs, V, false, twist, obsRow);
  vector<int> chain; vector<char> on(c, 0);
  for (int i = top; i >= 0; i = next[i]) { chain.push_back(i); on[i] = 1; }
  reverse(chain.begin(), chain.end());
  vector<Cut> rest;
  for (int i = 0; i < c; ++i) if (!on[i]) rest.push_back(cs[i]);
  string out = "C " + to_string(chain.size());
  vector<char> in(V, 0);
  size_t have = 0;
  for (int i : chain) {
    vector<int> own;
    for (int x : cs[i].set) if (!in[x]) { in[x] = 1; own.push_back(x); }
    have += own.size();
    if (have != cs[i].set.size()) die("chain is not nested");
    out += ' ' + to_string(cs[i].y) + ' ' + to_string(own.size());
    for (int x : own) out += ' ' + to_string(x);
  }
  return rest.empty() ? out : out + ' ' + packing(rest, V, false, twist, obsRow);
}

int main(int argc, char** argv) {
  if (argc < 8) die("usage: certify DEM SHOTS WITNESSES|- DEM_SHA SHOTS_SHA CERT STATS [--sparse|--tree] [--faults FILE] [--upper DEM UPPER_SHA]");
  bool sparse = false, tree = false; string upper, upperSha; ofstream faults;  // faults: a lightest fault of class 0 and of class 1 for every shot
  for (int i = 8; i < argc; ++i) {
    if (string(argv[i]) == "--sparse") sparse = true;
    else if (string(argv[i]) == "--tree") tree = true;  // no chains, for comparison
    else if (string(argv[i]) == "--faults" && i + 1 < argc) faults.open(argv[++i]);
    else if (string(argv[i]) == "--upper" && i + 2 < argc) { upper = argv[i + 1]; upperSha = argv[i + 2]; i += 2; }
    else die("unknown option");
  }
  ifstream fd(argv[1]), fs(argv[2]), fw;
  bool haveW = string(argv[3]) != "-";
  if (haveW) fw.open(argv[3]);
  string t, line; int m, n, k;
  getline(fd, line); fd >> t >> m >> n >> k;
  if (line != "qecdem 1") die("bad error model");
  if (k != 1) die("only one observable is supported");
  vector<Mech> M(n); ll total = 0;
  for (auto& e : M) {
    int a, o;
    fd >> t >> e.w >> a; e.det.resize(a); for (int& x : e.det) fd >> x;
    fd >> o; e.obs = o; for (int i = 0; i < o; ++i) fd >> a;
    if (!fd || t != "e") die("bad mechanism");
    if (e.det.size() > 2) die("model is not graphlike");
    if (e.w % 2) die("weights must be stored doubled");
    total += e.w;
  }
  // boundary splitting: potentials phi with phi(a) + phi(b) = L on every two-detector mechanism
  vector<vector<pair<int, int>>> nb(m);
  for (auto& e : M) if (e.det.size() == 2) { nb[e.det[0]].push_back({e.det[1], e.obs}); nb[e.det[1]].push_back({e.det[0], e.obs}); }
  vector<int> phi(m, -1), twist;
  for (int r = 0; r < m; ++r) if (phi[r] < 0) {
    vector<int> stack = {r}; phi[r] = 0;
    while (!stack.empty()) {
      int x = stack.back(); stack.pop_back();
      for (auto [y, o] : nb[x]) {
        if (phi[y] < 0) { phi[y] = phi[x] ^ o; stack.push_back(y); }
        else if (phi[y] != (phi[x] ^ o)) die("augmented system is not matchable by boundary splitting");
      }
    }
  }
  for (int x = 0; x < m; ++x) if (phi[x]) twist.push_back(x);
  const int Lr = m, B = m + 1;
  Graph G1, G0; G1.init(m + 2, B); G0.init(m + 2, B);
  for (int j = 0; j < n; ++j) {
    auto& e = M[j];
    int ob = e.obs; for (int x : e.det) ob ^= phi[x];
    int a = e.det.empty() ? B : e.det[0];
    int b1 = e.det.size() == 2 ? e.det[1] : (ob ? Lr : B), b0 = e.det.size() == 2 ? e.det[1] : B;
    G1.edge(a, b1, e.w, j); G0.edge(a, b0, e.w, j);
  }
  G1.close(upper.empty()); if (upper.empty()) G0.close();
  vector<ll> lo(n), hi(n), mid(n), cur;
  if (!upper.empty()) {
    ifstream fu(upper); getline(fu, line); getline(fu, line);
    for (int j = 0; j < n; ++j) {
      getline(fu, line); istringstream is(line); is >> t >> hi[j]; lo[j] = M[j].w;
      if (!is || hi[j] < lo[j] || hi[j] % 2) die("bad upper weights");
      mid[j] = (lo[j] + hi[j]) / 4 * 2;
      total += hi[j];
    }
  }

  ofstream out(argv[6], ios::binary), stats(argv[7]);
  out << "qeccert 1\ndem " << argv[4] << "\nshots " << argv[5] << "\n";
  if (!upper.empty()) out << "upper " << upperSha << "\n";
  if (!twist.empty()) { out << "twist " << m << " " << twist.size(); for (int x : twist) out << " " << x; out << "\n"; }
  stats << "shot,fired,pred,w_class0,w_class1,w_syndrome,gen_ns,cuts_opposite,bytes_syndrome,bytes_opposite,bytes_same\n";
  getline(fs, line); if (line != "qecshots 1") die("bad shots");
  ll huge = 2 * total + 2;
  for (int i = 0; getline(fs, line) && line != "end"; ++i) {
    istringstream is(line); int c, p; is >> t >> c; vector<int> fired(c); for (int& x : fired) is >> x;
    is >> p;
    auto t0 = chrono::steady_clock::now();
    int twistBit = 0; for (int x : fired) twistBit ^= phi[x];
    auto terminals = [&](int cl) { auto T = fired; if (cl ^ twistBit) T.push_back(Lr); return T; };
    auto text = [&](const Result& r) { return sparse ? packing(r.cuts, m + 2, true, twist, Lr)
      : tree ? packing(r.cuts, m + 2, false, twist, Lr) : chained(r.cuts, m + 2, twist, Lr); };
    auto fault = [&](char key, const vector<int>& f) { out << key << ' ' << f.size(); for (int j : f) out << ' ' << j; out << '\n'; };
    if (!upper.empty()) {
      auto best = [&](int cl, const vector<ll>& w) { auto T = terminals(cl); G1.weights = &w; for (int x : T) G1.from(x); return solve(G1, T, huge); };
      // lightest fault of class cl if `f` has weights `on` and everything else has weights `off`; R.value - weight of f in `margin`
      ll margin; auto at = [&](int cl, const vector<int>& f, const vector<ll>& on, const vector<ll>& off) {
        cur = off; ll w = 0; for (int j : f) { cur[j] = on[j]; w += on[j]; }
        Result r = best(cl, cur); margin = r.value >= INF ? INF : r.value - w; return r;
      };
      Result own = best(p, mid), other = best(1 - p, mid), pack;
      int q = own.value <= other.value ? p : 1 - p;  // class to prove
      Result e = q == p ? own : other; bool proven = false;
      for (int tries = 0; tries < 4 && e.value < INF && !proven; ++tries) {
        pack = at(1 - q, e.fault, hi, lo); proven = margin > 0;
        if (proven) break;
        Result better = best(q, cur);  // a lighter candidate at the corner that defeats this one
        if (better.fault == e.fault) break;
        e = better;
      }
      out << "shot " << i << "\n";
      if (proven) { fault(q == p ? 'w' : 'c', e.fault); out << (q == p ? "o " : "a ") << text(pack) << "\n"; }
      else if (q == p) {  // is there a model in the box where the other class wins?
        vector<Result> tryThese = {other};
        cur = lo; for (int j : e.fault) cur[j] = hi[j];
        tryThese.push_back(best(1 - p, cur));
        for (auto& f : tryThese) if (f.value < INF) {
          pack = at(p, f.fault, lo, hi);
          if (margin > 0) { fault('c', f.fault); out << "a " << text(pack) << "\n"; break; }
        }
      } else if (e.value < INF) { pack = at(p, e.fault, lo, hi); if (margin > 0) { fault('c', e.fault); out << "a " << text(pack) << "\n"; } }
      continue;
    }
    Result R[2];
    for (int cl = 0; cl < 2; ++cl) R[cl] = solve(G1, terminals(cl), huge);
    Result R0 = solve(G0, fired, huge);
    string o = text(R[1 - p]), h = text(R0), a;
    bool wrong = R[1 - p].value < R[p].value;
    if (wrong) a = text(R[p]);
    auto t1 = chrono::steady_clock::now();
    out << "shot " << i << "\n";
    if (haveW) { string w; getline(fw, w); if (!w.empty()) out << "w " << w << "\n"; }
    else if (R[p].value < INF) fault('w', R[p].fault);
    if (wrong) { fault('c', R[1 - p].fault); }
    if (R0.value < INF) out << "h " << h << "\n";
    if (wrong) out << "a " << a << "\n";
    out << "o " << o << "\n";
    if (faults.is_open()) for (auto& r : R) {
      if (r.value >= INF) { faults << "-\n"; continue; }
      faults << r.fault.size(); for (int j : r.fault) faults << ' ' << j; faults << '\n';
    }
    auto v = [](ll x) { return x >= INF ? ll(-1) : x; };
    stats << i << ',' << c << ',' << p << ',' << v(R[0].value) << ',' << v(R[1].value) << ',' << v(R0.value) << ','
          << chrono::duration_cast<chrono::nanoseconds>(t1 - t0).count() << ',' << R[1 - p].cuts.size() << ','
          << h.size() << ',' << o.size() << ',' << a.size() << '\n';
  }
  out << "end\n";
}
