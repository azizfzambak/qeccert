// Exhaustive audit of two statements that are proven on paper only, written without looking at the other scripts.
//   g++ -O2 -std=c++20 -o audit theory/audit.cpp && ./audit one EDGES KINDS && ./audit arc VERTICES KINDS
// one: every multigraph on s, x, y, b0, b1 with at most EDGES edges, each with one of the first KINDS intervals. Parallel edges, edges between
//      the two boundaries, zero weights, single points and unreachable vertices are included. One fired detector s, prediction `no flip`.
// arc: every acyclic network on VERTICES vertices, each ordered pair with no arc or one of the first KINDS intervals, and every arc e. "e is on a
//      longest path for some durations" is decided by going through all whole durations, the constructed model by listing all its faults.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
const long long INF = 1LL << 40;
const array<pair<int, int>, 6> KIND{{{0, 0}, {0, 2}, {1, 1}, {0, 1}, {1, 3}, {2, 2}}};
struct Edge { int a, b, lo, hi; };

[[noreturn]] void bad(const char* what, const vector<Edge>& E) {
  printf("COUNTEREXAMPLE %s\n", what);
  for (auto& e : E) printf("  %d-%d [%d,%d]\n", e.a, e.b, e.lo, e.hi);
  exit(1);
}

// min over outside faults of max over inside faults of l(F \ W) - h(W \ F); the fired set is given, b0 and b1 absorb parity
long long value(const vector<Edge>& E, int n, int b0, int b1, int fired) {
  static vector<int> in, out;
  in.clear(); out.clear();
  int m = E.size(), mask = ((1 << n) - 1) & ~(1 << b0) & ~(1 << b1);
  vector<int> odd(1 << m);
  for (int f = 0; f < 1 << m; ++f) {
    if (f) { int j = __builtin_ctz(f); odd[f] = odd[f & (f - 1)] ^ (1 << E[j].a) ^ (1 << E[j].b); }
    if ((odd[f] & mask) == fired) (odd[f] >> b1 & 1 ? out : in).push_back(f);
  }
  long long worst = INF;
  for (int F : out) {
    long long best = -INF;
    for (int W : in) {
      long long v = 0;
      for (int j = 0; j < m; ++j) if ((F ^ W) >> j & 1) v += F >> j & 1 ? E[j].lo : -E[j].hi;
      best = max(best, v);
    }
    worst = min(worst, best);
  }
  return worst;
}

long long total[2];
void one(const vector<Edge>& E) {
  const int n = 5, s = 0, b0 = 3, b1 = 4;
  bool holds = value(E, n, b0, b1, 1 << s) > 0;
  // distances by relaxation until nothing changes, so that no order of a queue matters
  array<long long, 5> D, lab, offer;
  D.fill(INF); D[b0] = 0;
  for (int r = 0; r < n; ++r) for (auto& e : E) { D[e.a] = min(D[e.a], D[e.b] + e.hi); D[e.b] = min(D[e.b], D[e.a] + e.hi); }
  lab.fill(INF); lab[b1] = 0; offer = lab;
  if (D[b1] < 0) lab[b1] = INF;
  for (int r = 0; r < n + 1; ++r) for (auto& e : E) for (int t = 0; t < 2; ++t) {
    int x = t ? e.a : e.b, y = t ? e.b : e.a;
    if (lab[x] >= INF) continue;
    long long z = lab[x] + e.lo;
    offer[y] = min(offer[y], z);
    if (z <= D[y]) lab[y] = min(lab[y], z);
  }
  if (holds != (lab[s] >= INF)) bad("one fired detector", E);
  if (holds && D[s] < INF) {      // the certificate of the paper: pi = offers
    bool ok = offer[s] > D[s] && offer[b1] == 0;
    for (auto& e : E) for (int t = 0; t < 2; ++t) {
      int x = t ? e.a : e.b, y = t ? e.b : e.a;
      if (offer[x] <= D[x] && offer[x] < INF && offer[y] > offer[x] + e.lo) ok = false;
    }
    if (!ok) bad("certificate", E);
  }
  ++total[holds];
}

void graphs(vector<Edge>& E, int from, int left, int kinds) {
  static const array<pair<int, int>, 10> P{{{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 3}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}}};
  one(E);
  if (!left) return;
  for (int i = from; i < 10 * kinds; ++i) {
    E.push_back({P[i / kinds].first, P[i / kinds].second, KIND[i % kinds].first, KIND[i % kinds].second});
    graphs(E, i, left - 1, kinds);
    E.pop_back();
  }
}

// ---- the reduction from longest paths ----
void walks(const vector<Edge>& A, int v, int t, int f, vector<int>& out) {
  if (v == t) { out.push_back(f); return; }
  for (int j = 0; j < (int)A.size(); ++j) if (A[j].a == v) walks(A, A[j].b, t, f | 1 << j, out);
}

void network(vector<Edge> A, int n) {
  vector<int> P;
  walks(A, 0, n - 1, 0, P);
  if (P.empty()) return;
  int used = 0;
  for (int p : P) used |= p;
  int m = A.size();
  int critical = 0;                 // bit j: arc j is on a longest path for some durations
  vector<int> d(m);
  for (int j = 0; j < m; ++j) d[j] = A[j].lo;
  while (true) {
    int best = -1, on = 0;
    for (int p : P) {
      int w = 0;
      for (int j = 0; j < m; ++j) if (p >> j & 1) w += d[j];
      if (w > best) best = w, on = 0;
      if (w == best) on |= p;
    }
    critical |= on;
    int j = 0;
    while (j < m && ++d[j] > A[j].hi) d[j] = A[j].lo, ++j;
    if (j == m) break;
  }
  // step 1 on the arcs that lie on some path
  vector<int> rank(n, 0);
  for (int v = 1; v < n; ++v) for (int j = 0; j < m; ++j) if (used >> j & 1 && A[j].b == v) rank[v] = max(rank[v], rank[A[j].a] + 1);
  int H = 0, len = rank[n - 1];
  for (int j = 0; j < m; ++j) if (used >> j & 1) H = max(H, A[j].hi);
  int M = (len + 2) * H + 1;
  for (int e = 0; e < m; ++e) if (used >> e & 1) {
    vector<Edge> E;
    int nv = n + 2, b0 = n, b1 = n + 1;
    for (int j = 0; j < m; ++j) if (used >> j & 1) {
      int k = rank[A[j].b] - rank[A[j].a], v = A[j].a;
      for (int i = 0; i < k; ++i) {
        int u = i + 1 == k ? A[j].b : nv++;
        int lo = i ? 0 : A[j].lo, hi = i ? 0 : A[j].hi;
        if (j == e && i == 0) { E.push_back({v, b1, M - hi, M - lo}); E.push_back({u, b0, 0, 0}); }
        else E.push_back({v, u, M - hi, M - lo});
        v = u;
      }
    }
    if (E.size() > 16) continue;
    bool holds = value(E, nv, b0, b1, 1 | 1 << (n - 1)) > 0;
    if (holds == (critical >> e & 1)) { printf("arc %d\n", e); bad("reduction", A); }
    ++total[holds];
  }
}

void networks(vector<Edge>& A, int n, int a, int b, int kinds) {
  if (a == n - 1) { network(A, n); return; }
  int a2 = b == n - 1 ? a + 1 : a, b2 = b == n - 1 ? a + 2 : b + 1;
  networks(A, n, a2, b2, kinds);
  for (int k = 0; k < kinds; ++k) {
    A.push_back({a, b, KIND[k].first, KIND[k].second});
    networks(A, n, a2, b2, kinds);
    A.pop_back();
  }
}

int main(int argc, char** argv) {
  if (argc != 4) return 2;
  int size = atoi(argv[2]), kinds = atoi(argv[3]);
  vector<Edge> E;
  if (!strcmp(argv[1], "one")) graphs(E, 0, size, kinds); else networks(E, size, 0, 1, kinds);
  printf("%s size %d intervals %d: %lld hold, %lld do not hold, no disagreement\n", argv[1], size, kinds, total[1], total[0]);
}
