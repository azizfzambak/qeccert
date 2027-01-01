// Class weights Z_0, Z_1 of a detector error model by a pruned forward recursion, with a bound on what is lost.
//
// Forward: mechanisms in order, equal parity states merged, a detector is tested once no later mechanism touches it.
// Bound: a dropped state (or a child that is never created) of mass m can add at most m * g to a class, where g comes
// from a backward recursion that tracks only some parities. The parity of detector u is tracked from step start[u]
// on; before that the larger of its two values is used. Both only increase g. Several sets, the smallest g counts.
// A decision is certified if the kept mass of one class exceeds the kept mass plus the charge of the other.
// Rounding: every operation is rounded up, so table entries, charges and upper bounds are safe. A kept mass is too
// large by a relative error far below 1e-9, which LOWER removes before it is used as a lower bound.
//
// Which parities to track (sampling), how far to prune and the sequence of stages only affect time and tightness.
//
// usage: certified_beam MODEL SHOTS [STAGES]     stages "bits,sets,states,rel;..." where rel is the pruning level
// output per shot: index Z_0 Z_1 charge_0 charge_1 certified stage seconds(of each stage)
#include <algorithm>
#include <array>
#include <cfenv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>

using Key = unsigned __int128;
using U = uint64_t;
using Table = std::vector<float>;
constexpr double LOWER = 1 - 1e-9;
constexpr int SLOTS = 128, SEGMENT = 16, KEEP = 3, MAX_SETS = 4;

static U pext(Key x, Key mask) {
    const U low = U(mask), high = U(mask >> 64), r = _pext_u64(U(x), low);
    return high ? r | _pext_u64(U(x >> 64), high) << __builtin_popcountll(low) : r;
}
static int ones(Key x) { return __builtin_popcountll(U(x)) + __builtin_popcountll(U(x >> 64)); }
static double seconds() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

struct Flip { Key mask; float r; double odds; };
struct Model {
    int n = 0;
    std::vector<std::vector<Flip>> flips;                     // by step; step v ends with the test of detector v
    std::vector<Key> open, close;                             // slots in use during step v; slot of detector v
    std::vector<std::array<int, SLOTS>> owner;                // detector of each slot during step v
    std::vector<int> from;                                    // step in which a detector is opened
    std::vector<int> position;                                // place of each detector in the order

    explicit Model(const char* file) {
        std::ifstream in(file);
        int m;
        if (!(in >> n >> m)) { std::cerr << "cannot read the model\n"; std::exit(2); }
        position.resize(n);
        std::vector<char> seen(n, 0);
        for (int i = 0, v; i < n; i++) {
            if (!(in >> v) || v < 0 || v >= n || seen[v]) { std::cerr << "the order is not a permutation of the detectors\n"; std::exit(2); }
            seen[v] = 1; position[v] = i;
        }
        struct Mech { int obs; double p; std::vector<int> at; };
        std::vector<std::vector<Mech>> first(n);
        from.resize(n);
        std::iota(from.begin(), from.end(), 0);
        for (int i = 0; i < m; i++) {
            Mech e; int k;
            if (!(in >> e.obs >> e.p >> k) || k < 1 || (e.obs != 0 && e.obs != 1) || !(e.p > 0 && e.p < 1)) { std::cerr << "bad mechanism " << i << "\n"; std::exit(2); }
            for (int j = 0, v; j < k; j++) { if (!(in >> v) || v < 0 || v >= n) { std::cerr << "bad detector in mechanism " << i << "\n"; std::exit(2); } e.at.push_back(position[v]); }
            std::sort(e.at.begin(), e.at.end());
            if (std::adjacent_find(e.at.begin(), e.at.end()) != e.at.end()) { std::cerr << "repeated detector in mechanism " << i << "\n"; std::exit(2); }
            for (int u : e.at) from[u] = std::min(from[u], e.at[0]);
            first[e.at[0]].push_back(e);
        }
        flips.resize(n); open.resize(n); close.resize(n); owner.resize(n);
        std::vector<int> slot(n, -1);
        std::array<int, SLOTS> now;
        now.fill(-1);
        Key used = 1;                                         // bit 0 is the logical value
        for (int v = 0; v < n; v++) {
            auto visit = [&](int u) {
                if (slot[u] >= 0) return;
                int s = 1;
                while (s < SLOTS && (used >> s & 1)) s++;
                if (s == SLOTS) { std::cerr << "too many open detectors\n"; std::exit(2); }
                slot[u] = s; used |= Key(1) << s; now[s] = u;
            };
            visit(v);
            std::stable_sort(first[v].begin(), first[v].end(), [](const Mech& a, const Mech& b) { return a.p > b.p; });
            for (const Mech& e : first[v]) {
                Key f = e.obs & 1;
                for (int u : e.at) { visit(u); f ^= Key(1) << slot[u]; }
                volatile double minus = e.p + -1.0;           // rounded up, so 1 - p is rounded down
                volatile double odds = e.p / -minus;
                volatile float r = float(odds);
                flips[v].push_back({f, r, odds});
            }
            open[v] = used; owner[v] = now; close[v] = Key(1) << slot[v];
            used &= ~close[v]; now[slot[v]] = -1;
        }
    }
};

// d[y] = s[y] + r s[y ^ f]
static void apply(const float* s, float* d, size_t size, U f, float r) {
    if (size < 16) { for (size_t y = 0; y < size; y++) d[y] = s[y] + r * s[y ^ f]; return; }
    alignas(64) int t[16];
    for (int i = 0; i < 16; i++) t[i] = i ^ int(f & 15);
    const __m512i order = _mm512_load_si512(t);
    const __m512 odds = _mm512_set1_ps(r);
    const U high = f & ~U(15);
    for (size_t y = 0; y < size; y += 16)
        _mm512_storeu_ps(d + y, _mm512_fmadd_ps(odds, _mm512_permutexvar_ps(order, _mm512_loadu_ps(s + (y ^ high))), _mm512_loadu_ps(s + y)));
}

static void apply0(const float* s, float* d, size_t size, U f, float r, const float* al, const float* be, int m) {
    alignas(64) int t[16]; for (int i = 0; i < 16; i++) t[i] = i ^ int(f & 15);
    if (size < 16) { for (size_t y = 0; y < size; y++) { float g = 0; for (int c = 0; c < m; c++) g = std::max(g, s[y]*al[c] + r*s[y^f]*be[c]); d[y] = g; } return; }
    const __m512i order = _mm512_load_si512(t); const U high = f & ~U(15);
    for (size_t y = 0; y < size; y += 16) {
        const __m512 A = _mm512_loadu_ps(s + y), B = _mm512_mul_ps(_mm512_set1_ps(r), _mm512_permutexvar_ps(order, _mm512_loadu_ps(s + (y ^ high))));
        __m512 g = _mm512_setzero_ps();
        for (int c = 0; c < m; c++) g = _mm512_max_ps(g, _mm512_fmadd_ps(A, _mm512_set1_ps(al[c]), _mm512_mul_ps(B, _mm512_set1_ps(be[c]))));
        _mm512_storeu_ps(d + y, g);
    }
}
static Key _pdep(U x, Key m) { const U l = U(m), h = U(m >> 64); return Key(_pdep_u64(x, l)) | Key(_pdep_u64(x >> __builtin_popcountll(l), h)) << 64; }
using Pair = std::array<float, 2>;
struct Weights {                                              // product of the weights of a state's untracked bits
    int parts = 0; std::array<std::array<float, 256>, 16> part;
    float operator()(Key k) const { float x = part[0][U(k) & 255]; for (int i = 1; i < parts; i++) x *= part[i][U(k >> (8 * i)) & 255]; return x; }
};
// One choice of tracked parities and its backward tables. A table of step v, position i is the bound for a state after
// the first i mechanisms of the step, times 2^scale[v].
struct Relaxation {
    const Model& M;
    const std::vector<char>& fired;
    std::vector<int> start, load;
    std::vector<Key> mask;
    std::vector<int> scale;
    std::vector<std::vector<Table>> at;                       // tables of the segment in use
    std::vector<Table> mark; std::vector<int> mark_scale;     // table after step v-1 for v a multiple of SEGMENT
    Table spare;
    double total[2] = {0, 0};
    bool weighted = false; double eps = 1e-4;
    std::vector<Pair> w; std::vector<std::vector<Pair>> mark_w; std::vector<std::vector<Weights>> wat;

    Relaxation(const Model& model, const std::vector<char>& f)
        : M(model), fired(f), start(M.n), load(M.n, 2), mask(M.n), scale(M.n), at(M.n), mark(M.n / SEGMENT + 2), mark_scale(M.n / SEGMENT + 2) {
        std::iota(start.begin(), start.end(), 0);
    }
    bool extend(int u, int bits) {
        bool any = false;
        while (start[u] > M.from[u] && load[start[u] - 1] < bits) { load[--start[u]]++; any = true; }
        return any;
    }
    void masks() {
        for (int v = 0; v < M.n; v++) {
            mask[v] = 1;
            for (int b = 1; b < SLOTS; b++) if ((M.open[v] >> b & 1) && start[M.owner[v][b]] <= v) mask[v] |= Key(1) << b;
        }
    }
    bool forgotten_before(int v, int b) const { const int u = M.owner[v][b]; return (mask[v] >> b & 1) && M.from[u] < v && start[u] == v; }


    Weights weights(int v) const {
        Weights r; const Key rest = M.open[v] & ~mask[v];
        for (int i = 0; i < 16; i++) {
            if (!(M.open[v] >> (8 * i))) break;
            r.parts = i + 1; auto& P = r.part[i]; P[0] = 1;
            for (int b = 0; b < 8; b++) {
                const bool on = rest >> (8 * i + b) & 1; const Pair W = on ? w[M.owner[v][8 * i + b]] : Pair{1.f, 1.f};
                for (int y = 0; y < 1 << b; y++) { P[y | 1 << b] = P[y] * W[1]; P[y] *= W[0]; }
            }
        }
        return r;
    }
    // The parity of u (table bit q) stops being tracked: T(y,b) <= T'(y) w(b).
    void forget(Table& x, U q, int u) {
        const float cut = float(*std::max_element(x.begin(), x.end()) * eps);
        float r01 = 0, r10 = 0;
        for (size_t h = 0; h < x.size(); h += 2 * q) for (size_t y = h; y < h + q; y++) {
            const float A = x[y], B = x[y + q], m = std::max(std::max(A, B), cut);
            if (m > 0) { r10 = std::max(r10, B / m); r01 = std::max(r01, A / m); }
        }
        float a0 = 1, a1 = 1;
        if (r10 < r01) a1 = std::max(1e-4f, r10); else a0 = std::max(1e-4f, r01);
        const float i0 = 1 / a0, i1 = 1 / a1;
        for (size_t h = 0; h < x.size(); h += 2 * q) for (size_t y = h; y < h + q; y++) x[y] = x[y + q] = std::max(x[y] * i0, x[y + q] * i1);
        w[u] = {a0, a1};
    }
    // One mechanism: new weights w' (free choice), then T'(y) = max over patterns b of [T(y) w(b) + r T(y^a) w(b^B)] / w'(b).
    void flip(int v, int i, Table& t) {
        const Key Q = mask[v]; const auto& F = M.flips[v];
        const U a = pext(F[i].mask & Q, Q); const float r = F[i].r; const size_t size = t.size();
        int us[16], k = 0; double rr = 1;
        for (int b = 1; b < SLOTS; b++) if ((F[i].mask & ~Q) >> b & 1) { const int u = M.owner[v][b]; const float lo = std::min(w[u][0], w[u][1]); if (lo < 1) { if (k == 8) { std::fputs("mechanism too large\n", stderr); std::exit(2); } us[k++] = u; rr *= lo; } }
        if (!k) { if (!a) { const float g = 1 + r; for (float& y : t) y *= g; } else { apply(t.data(), spare.data(), size, a, r); t.swap(spare); } return; }
        float th = r;
        if (a) { const float cut = float(*std::max_element(t.begin(), t.end()) * eps); float g = 0; for (size_t y = 0; y < size; y++) g = std::max(g, t[y ^ a] / std::max(std::max(t[y], cut), 1e-30f)); th = r * g; }
        Pair nw[8];
        const double need = std::min(1.0, (rr + th) / (1 + th * rr)), pw = std::log(need) / std::log(rr);
        for (int j = 0; j < k; j++) { const Pair W = w[us[j]]; const int c = W[1] > W[0]; nw[j][c] = 1; nw[j][1 - c] = std::clamp(float(std::pow(double(W[1 - c]), pw)), 1e-6f, 1.f); }
        float al[256], be[256]; int m = 0;
        for (int b = 0; b < 1 << k; b++) {
            float A = 1, B = 1, lo = -1;
            for (int j = 0; j < k; j++) { const int e = b >> j & 1; A *= w[us[j]][e]; B *= w[us[j]][1 - e]; lo *= nw[j][e]; }
            lo = -lo; A /= lo; B /= lo;                       // lo is rounded down
            bool dominated = false;
            for (int c = 0; c < m; c++) dominated |= al[c] >= A && be[c] >= B;
            if (dominated) continue;
            int z = 0;
            for (int c = 0; c < m; c++) if (!(A >= al[c] && B >= be[c])) { al[z] = al[c]; be[z++] = be[c]; }
            m = z; al[m] = A; be[m++] = B;
        }
        for (int j = 0; j < k; j++) w[us[j]] = nw[j];
        if (!a) { float g = 0; for (int c = 0; c < m; c++) g = std::max(g, al[c] + r * be[c]); for (float& y : t) y *= g; return; }
        apply0(t.data(), spare.data(), size, a, r, al, be, m); t.swap(spare);
    }

    void step(int v, Table& next, int& ex, std::vector<Table>* store, int every) {
        const Key Q = mask[v];
        const size_t size = size_t(1) << ones(Q);
        const U own = pext(M.close[v] & Q, Q), want = fired[v] ? own : 0;
        Table t(size, 0.0f);
        if (v == M.n - 1) {
            ex = 60;
            for (size_t y = 0; y < size; y++) if ((y & own) == want && !(y & 1)) t[y] = 0x1p60f;
        } else {
            const Key N = mask[v + 1];
            for (int b = 1; b < SLOTS; b++) if (forgotten_before(v + 1, b)) {
                const U q = pext(Key(1) << b, N);
                if (weighted) { forget(next, q, M.owner[v + 1][b]); continue; }
                for (size_t h = 0; h < next.size(); h += 2 * q) for (size_t y = h; y < h + q; y++) next[y] = std::max(next[y], next[y + q]);
            }
            std::vector<U> image;
            for (int b = 0; b < SLOTS; b++) if (Q >> b & 1) image.push_back(pext((Key(1) << b) & ~M.close[v] & N, N));
            const int low = int(image.size()) / 2, high = int(image.size()) - low;
            std::vector<U> A(size_t(1) << low), C(size_t(1) << high);
            for (size_t i = 1; i < A.size(); i++) A[i] = A[i & (i - 1)] | image[__builtin_ctzll(i)];
            for (size_t i = 1; i < C.size(); i++) C[i] = C[i & (i - 1)] | image[low + __builtin_ctzll(i)];
            for (size_t y = 0; y < size; y++) if ((y & own) == want) t[y] = next[A[y & (A.size() - 1)] | C[y >> low]];
        }
        const auto& F = M.flips[v];
        const int count = int(F.size());
        if (store) { scale[v] = ex; store->assign(count + 1, {}); (*store)[count] = t; if (weighted) { wat[v].assign(count + 1, {}); wat[v][count] = weights(v); } }
        spare.resize(size);
        if (weighted) for (int i = count; i-- > 0;) {
            flip(v, i, t);
            if (store && i % every == 0) { (*store)[i] = t; wat[v][i] = weights(v); }
        }
        else for (int i = count; i > 0;) {
            // mechanisms that look alike in the tracked parities are combined, down to the next stored position
            const int stop = store ? (i - 1) / every * every : 0;
            U f[64]; float r[64]; int k = 0;
            float factor = 1;
            for (; i > stop; i--) {
                const U g = pext(F[i - 1].mask & Q, Q);
                if (!g) { factor *= 1 + F[i - 1].r; continue; }
                int j = 0;
                while (j < k && f[j] != g) j++;
                if (j == k && k < 64) { f[k] = g; r[k++] = F[i - 1].r; }
                else if (j == k) { apply(t.data(), spare.data(), size, g, F[i - 1].r); t.swap(spare); }
                else { factor *= 1 + r[j] * F[i - 1].r; r[j] += F[i - 1].r; }   // (1+aX)(1+bX) <= (1+ab)(1+(a+b)X)
            }
            for (int j = 0; j < k; j++) { apply(t.data(), spare.data(), size, f[j], r[j]); t.swap(spare); }
            if (factor != 1) for (float& x : t) x *= factor;
            if (store) (*store)[stop] = t;
        }
        if (weighted) for (int b = 1; b < SLOTS; b++) if ((M.open[v] & ~Q) >> b & 1) { const int u = M.owner[v][b]; if (M.from[u] == v && w[u][0] != 1) for (float& y : t) y *= w[u][0]; }
        next.swap(t);
        const float top = *std::max_element(next.begin(), next.end());
        float s = 1;
        if (top > 0x1p95f) { s = 0x1p-40f; ex -= 40; } else if (top > 0 && top < 0x1p55f) { s = 0x1p40f; ex += 40; }
        if (s != 1) for (float& x : next) x *= s;
    }
    void sweep() {
        Table x; int ex = 60;
        w.assign(M.n, {1.f, 1.f}); mark_w.resize(mark.size()); wat.resize(M.n);
        for (int v = M.n - 1; v >= 0; v--) {
            step(v, x, ex, nullptr, 1);
            if (v % SEGMENT == 0) { mark[v / SEGMENT] = x; mark_scale[v / SEGMENT] = ex; if (weighted) mark_w[v / SEGMENT] = w; }
        }
        for (int l : {0, 1}) total[l] = std::ldexp(double(x[l]), -ex);
    }
    void load_segment(int v, int every) {
        const int end = std::min(M.n, v + SEGMENT);
        Table x; int ex = 60;
        if (end < M.n) { x = mark[end / SEGMENT]; ex = mark_scale[end / SEGMENT]; if (weighted) w = mark_w[end / SEGMENT]; }
        else w.assign(M.n, {1.f, 1.f});
        for (int w = std::max(0, v - SEGMENT); w < v; w++) { at[w].clear(); if (weighted) wat[w].clear(); }
        for (int w = end - 1; w >= v; w--) step(w, x, ex, &at[w], every);
    }
    // Sample fault sets of the relaxed problem; count how often an ignored parity comes out wrong. Needs sweep().
    std::vector<int> broken(int samples, std::mt19937& gen) {
        std::vector<Key> y(samples);
        std::vector<int> wrong(M.n, 0);
        auto uniform = [&] { return float(gen() >> 8) * 0x1p-24f; };
        for (Key& k : y) k = uniform() * (total[0] + total[1]) < total[1] ? 1 : 0;
        std::vector<U> q(samples);
        for (int v = 0; v < M.n; v++) {
            if (v % SEGMENT == 0) load_segment(v, 1);
            const Key Q = mask[v];
            for (int j = 0; j < samples; j++) q[j] = pext(y[j], Q);
            if (v) for (int b = 1; b < SLOTS; b++) if (forgotten_before(v, b)) {
                const U bit = pext(Key(1) << b, Q);
                const float* P = at[v][0].data();
                for (int j = 0; j < samples; j++) if (P[q[j] ^ bit] > P[q[j]]) { q[j] ^= bit; y[j] ^= Key(1) << b; wrong[M.owner[v][b]]++; }
            }
            for (size_t i = 0; i < M.flips[v].size(); i++) {
                const U f = pext(M.flips[v][i].mask & Q, Q);
                const float r = M.flips[v][i].r, *P = at[v][i + 1].data();
                for (int j = 0; j < samples; j++) {
                    const float stay = P[q[j]], go = r * P[q[j] ^ f];
                    if (uniform() * (stay + go) < go) { y[j] ^= M.flips[v][i].mask; q[j] ^= f; }
                }
            }
            for (Key& k : y) { if (bool(k & M.close[v]) != bool(fired[v])) wrong[v]++; k &= ~M.close[v]; }
        }
        return wrong;
    }
    // Forward masses of the relaxed problem at the start of each step, over the parities tracked there.
    std::vector<Table> front;
    void fronts() {
        front.assign(M.n, {});
        Table a{1.0f, 0.0f}, b;                               // over mask[0] without fresh bits
        Key have = 1;
        for (int v = 0; v < M.n; v++) {
            if (v % SEGMENT == 0) load_segment(v, 1000);
            const Key Q = mask[v]; const size_t size = size_t(1) << ones(Q);
            b.assign(size, 0.f);
            Key fresh = 0; for (int c = 1; c < SLOTS; c++) if ((Q >> c & 1) && !(have >> c & 1) && M.from[M.owner[v][c]] < v) fresh |= Key(1) << c;
            const Table& P = at[v][0];
            std::vector<U> sub; { const U f = pext(fresh, Q); U z = 0; do { sub.push_back(z); z = (z - f) & f; } while (z); }
            const Key common = have & Q;
            for (size_t y = 0; y < a.size(); y++) if (a[y] > 0) {
                const U z = pext(_pdep(y, have) & common, Q); U best = z;
                for (U q : sub) if (P[z | q] > P[best]) best = z | q;
                b[best] += a[y];
            }
            front[v] = b;
            spare.resize(size);
            for (const Flip& f : M.flips[v]) { const U g = pext(f.mask & Q, Q); if (g) { apply(b.data(), spare.data(), size, g, f.r); b.swap(spare); } }
            const U own = pext(M.close[v] & Q, Q), want = fired[v] ? own : 0;
            have = Q & ~M.close[v]; a.assign(size_t(1) << ones(have), 0.f); float top = 0;
            for (size_t y = 0; y < size; y++) if ((y & own) == want) { const U z = pext(_pdep(y, Q) & have, have); a[z] = b[y]; top = std::max(top, b[y]); }
            for (float& x : a) x /= top;
        }
    }
    // Drop tracked parities, cheapest first, until at most `bits` are left in each step. Needs sweep().
    void shrink(int bits, double freebie) {
        fronts();
        const std::vector<Key> was = mask;
        w.assign(M.n, {1.f, 1.f});
        Table x, a; int ex = 60;
        for (int v = M.n - 1; v >= 0; v--) {
            Key Q = 1; for (int b = 1; b < SLOTS; b++) if ((M.open[v] >> b & 1) && start[M.owner[v][b]] <= v) Q |= Key(1) << b;
            mask[v] = Q;
            step(v, x, ex, nullptr, 1);
            if (!v) break;
            const size_t size = x.size(); a.assign(size, 0.f);
            { const Table& f = front[v]; for (size_t y = 0; y < f.size(); y++) if (f[y] > 0) a[pext(_pdep(y, was[v]) & Q, Q)] += f[y]; front[v].clear(); front[v].shrink_to_fit(); }
            Table t = x; std::vector<int> cand;
            auto fold = [&](U q) { for (size_t h = 0; h < size; h += 2 * q) for (size_t y = h; y < h + q; y++) { t[y] = t[y + q] = std::max(t[y], t[y + q]); } };
            for (int b = 1; b < SLOTS; b++) if (Q >> b & 1) { const int u = M.owner[v][b]; if (M.from[u] >= v) continue; if (start[u] == v) fold(pext(Key(1) << b, Q)); else cand.push_back(b); }
            for (;;) {
                double base = 0; for (size_t y = 0; y < size; y++) base += double(a[y] * t[y]);
                double best = 1e300; int who = -1;
                for (int b : cand) {
                    const U q = pext(Key(1) << b, Q); double c = 0;
                    for (size_t h = 0; h < size; h += 2 * q) { float z = 0; for (size_t y = h; y < h + q; y++) z += (a[y] + a[y + q]) * std::max(t[y], t[y + q]); c += z; }
                    if (c < best) { best = c; who = b; }
                }
                if (who < 0 || (int(cand.size()) <= bits - 2 && best > base * (1 + freebie))) break;
                fold(pext(Key(1) << who, Q)); cand.erase(std::find(cand.begin(), cand.end(), who));
                const int u = M.owner[v][who];
                for (; start[u] < v; start[u]++) load[start[u]]--;
            }
        }
        masks(); sweep();
    }
    // Track more parities, up to `bits` per step: first those whose loss costs most.
    void grow(int bits, int rounds, int samples, std::mt19937& gen) {
        for (int k = rounds; k-- > 0;) {
            masks(); sweep();
            const std::vector<int> wrong = broken(samples, gen);
            std::vector<int> order(M.n);
            std::iota(order.begin(), order.end(), 0);
            std::stable_sort(order.begin(), order.end(), [&](int a, int b) { return wrong[a] > wrong[b]; });
            int done = 0;
            for (int u : order) {
                if (!wrong[u] || (k && done >= M.n / 10)) break;
                done += extend(u, bits - k);
            }
        }
    }
};

struct Signed { Key key; double u, a, b; std::array<uint32_t, 4> q; };
struct State { Key key; double mass; std::array<uint32_t, MAX_SETS> q; };

class Index {                                                 // open addressing; clearing changes the stamp
    std::vector<Key> key; std::vector<uint32_t> stamp, at; uint32_t now = 0; int bits;
public:
    explicit Index(int b) : key(size_t(1) << b), stamp(size_t(1) << b, 0), at(size_t(1) << b), bits(b) {}
    size_t capacity() const { return key.size(); }
    void clear() { now++; }
    uint32_t find_or_insert(Key k, uint32_t fresh) {
        const U wrap = key.size() - 1;
        U h = (U(k) ^ U(k >> 64) * 0xD6E8FEB86659FD93u) * 0x9E3779B97F4A7C15u >> (64 - bits);
        while (stamp[h] == now && key[h] != k) h = (h + 1) & wrap;
        if (stamp[h] != now) { stamp[h] = now; key[h] = k; at[h] = fresh; }
        return at[h];
    }
};

struct Result { double z[2] = {0, 0}, charge[2] = {0, 0}; size_t peak = 0; };

static Result forward(const Model& M, const std::vector<char>& fired, std::vector<Relaxation>& R, size_t width, double floor0) {
    const int S = int(R.size());
    int b = 12;
    while ((size_t(1) << b) < 16 * width) b++;
    Index index(b);
    Result out;
    std::vector<State> list{{0, 1.0, {}}};
    std::vector<double> more, score, sorted;
    double floor = floor0;
    const float* P[MAX_SETS]; double unit[MAX_SETS];
    const Weights* W[MAX_SETS];
    auto bounds = [&](const std::array<uint32_t, MAX_SETS>& q, Key key) {
        const double c0 = R[0].weighted ? unit[0] * (*W[0])(key) : unit[0];
        double b0 = P[0][q[0]] * c0, b1 = P[0][q[0] ^ 1] * c0;
        for (int j = 1; j < S; j++) { const double c = R[j].weighted ? unit[j] * (*W[j])(key) : unit[j]; b0 = std::min(b0, P[j][q[j]] * c); b1 = std::min(b1, P[j][q[j] ^ 1] * c); }
        return std::array<double, 2>{b0, b1};
    };
    auto charge = [&](double mass, const std::array<double, 2>& g) { out.charge[0] += mass * g[0]; out.charge[1] += mass * g[1]; };
    for (int v = 0; v < M.n; v++) {
        if (v % SEGMENT == 0) for (Relaxation& r : R) r.load_segment(v, KEEP);
        for (int j = 0; j < S; j++) { unit[j] = std::ldexp(1.0, -R[j].scale[v]); for (State& s : list) s.q[j] = uint32_t(pext(s.key, R[j].mask[v])); }
        auto reindex = [&] { index.clear(); for (uint32_t i = 0; i < list.size(); i++) index.find_or_insert(list[i].key, i); };
        auto prune = [&](int position) {
            for (int j = 0; j < S; j++) { P[j] = R[j].at[v][position].data(); if (R[j].weighted) W[j] = &R[j].wat[v][position]; }
            std::vector<std::array<double, 2>> g(list.size());
            score.resize(list.size());
            for (size_t i = 0; i < list.size(); i++) { g[i] = bounds(list[i].q, list[i].key); score[i] = list[i].mass * std::max(g[i][0], g[i][1]); }
            floor = floor0;
            if (list.size() > width) {
                sorted = score;
                std::nth_element(sorted.begin(), sorted.begin() + width, sorted.end(), std::greater<>());
                floor = std::max(floor, sorted[width]);
            }
            size_t kept = 0;
            for (size_t i = 0; i < list.size(); i++) { if (score[i] > floor) list[kept++] = list[i]; else charge(list[i].mass, g[i]); }
            list.resize(kept);
        };
        reindex();
        const auto& F = M.flips[v];
        const int count = int(F.size());
        for (int i = 0; i < count; i++) {
            // The table at an earlier position of the step is never smaller, so it bounds the children too.
            const int position = i + 1 == count ? count : (i + 1) / KEEP * KEEP;
            for (int j = 0; j < S; j++) { P[j] = R[j].at[v][position].data(); if (R[j].weighted) W[j] = &R[j].wat[v][position]; }
            std::array<uint32_t, MAX_SETS> f{};
            for (int j = 0; j < S; j++) f[j] = uint32_t(pext(F[i].mask & R[j].mask[v], R[j].mask[v]));
            const uint32_t before = uint32_t(list.size());
            more.assign(before, 0.0);
            const double odds = F[i].odds;
            for (uint32_t s = 0; s < before; s++) {
                const double mass = odds * list[s].mass;
                std::array<uint32_t, MAX_SETS> q = list[s].q;
                for (int j = 0; j < S; j++) q[j] ^= f[j];
                const auto g = bounds(q, list[s].key ^ F[i].mask);
                if (mass * std::max(g[0], g[1]) <= floor) { charge(mass, g); continue; }
                const Key other = list[s].key ^ F[i].mask;
                const uint32_t j = index.find_or_insert(other, uint32_t(list.size()));
                if (j == list.size()) list.push_back({other, mass, q});
                else if (j < before) more[j] += mass;
                else list[j].mass += mass;
            }
            for (uint32_t s = 0; s < before; s++) list[s].mass += more[s];
            out.peak = std::max(out.peak, list.size());
            if (list.size() > 2 * width && i + 1 < count) { prune(position); reindex(); }
        }
        prune(count);
        size_t kept = 0;
        for (const State& s : list) if (bool(s.key & M.close[v]) == bool(fired[v])) { list[kept] = s; list[kept++].key &= ~M.close[v]; }
        list.resize(kept);
    }
    for (const State& s : list) out.z[int(s.key & 1)] += s.mass;
    return out;
}


// Signed pair pass: u >= max over node policies of A - tB. State bit 0 is the logical value the later mechanisms still have to supply.
struct Out { double V = 0, E = 0, a = 0, b = 0; size_t peak = 0; };
static Out pair(const Model& M, const std::vector<char>& fired, std::vector<Relaxation>& R, size_t width, double floor0,
                double t, int w, double shrink, std::vector<std::vector<double>>* slope,
                const std::vector<std::vector<char>>* fix = nullptr, std::vector<std::vector<double>>* loss = nullptr) {
    const int S = int(R.size());
    int b = 12; while ((size_t(1) << b) < 16 * width) b++;
    Index index(b); Out out;
    std::vector<Signed> list{{Key(w), 1.0, 1.0, 0.0, {}}, {Key(1 - w), -t, 0.0, 1.0, {}}};
    std::vector<std::array<double, 3>> more; std::vector<double> score, sorted;
    double floor = floor0;
    const float* P[MAX_SETS]; double unit[MAX_SETS]; const Weights* W[MAX_SETS];
    auto bound = [&](const std::array<uint32_t, 4>& q, Key key) {
        double g = 1e300;
        for (int j = 0; j < S; j++) { const double c = R[j].weighted ? unit[j] * (*W[j])(key) : unit[j]; g = std::min(g, P[j][q[j]] * c); }
        return g;
    };
    auto drop = [&](double u, double g) { if (u > 0) out.E += u * g; };
    for (int v = 0; v < M.n; v++) {
        if (v % SEGMENT == 0) for (Relaxation& r : R) r.load_segment(v, KEEP);
        for (int j = 0; j < S; j++) { unit[j] = std::ldexp(1.0, -R[j].scale[v]); for (Signed& s : list) s.q[j] = uint32_t(pext(s.key, R[j].mask[v])); }
        auto reindex = [&] { index.clear(); for (uint32_t i = 0; i < list.size(); i++) index.find_or_insert(list[i].key, i); };
        auto prune = [&](int position) {
            for (int j = 0; j < S; j++) { P[j] = R[j].at[v][position].data(); if (R[j].weighted) W[j] = &R[j].wat[v][position]; }
            std::vector<double> g(list.size()); score.resize(list.size());
            for (size_t i = 0; i < list.size(); i++) { g[i] = bound(list[i].q, list[i].key); score[i] = std::fabs(list[i].u) * g[i]; }
            floor = floor0;
            if (list.size() > width) { sorted = score; std::nth_element(sorted.begin(), sorted.begin() + width, sorted.end(), std::greater<>()); floor = std::max(floor, sorted[width]); }
            size_t kept = 0;
            for (size_t i = 0; i < list.size(); i++) { if (score[i] > floor) list[kept++] = list[i]; else drop(list[i].u, g[i]); }
            list.resize(kept);
        };
        reindex();
        const auto& F = M.flips[v]; const int count = int(F.size());
        if (slope) (*slope)[v].assign(count, 0.0);
        if (loss) (*loss)[v].assign(count, 0.0);
        for (int i = 0; i < count; i++) {
            const int position = i + 1 == count ? count : (i + 1) / KEEP * KEEP;
            for (int j = 0; j < S; j++) { P[j] = R[j].at[v][position].data(); if (R[j].weighted) W[j] = &R[j].wat[v][position]; }
            std::array<uint32_t, 4> f{};
            for (int j = 0; j < S; j++) f[j] = uint32_t(pext(F[i].mask & R[j].mask[v], R[j].mask[v]));
            const uint32_t before = uint32_t(list.size());
            more.assign(before, {0, 0, 0});
            const double hi = F[i].odds, lo = -((-hi) * shrink);
            double sl = 0, plus = 0, minus = 0; const char mode = fix ? (*fix)[v][i] : 0;
            for (uint32_t s = 0; s < before; s++) {
                const double rate = mode == 1 ? hi : mode == 2 ? lo : list[s].u > 0 ? hi : lo, u = rate * list[s].u, a = rate * list[s].a, bb = rate * list[s].b;
                std::array<uint32_t, 4> q = list[s].q; for (int j = 0; j < S; j++) q[j] ^= f[j];
                const Key other = list[s].key ^ F[i].mask;
                const double g = bound(q, other);
                sl += list[s].u * g; if (list[s].u > 0) plus += list[s].u * g; else minus -= list[s].u * g;
                if (std::fabs(u) * g <= floor) { drop(u, g); continue; }
                const uint32_t j = index.find_or_insert(other, uint32_t(list.size()));
                if (j == list.size()) list.push_back({other, u, a, bb, q});
                else if (j < before) { more[j][0] += u; more[j][1] += a; more[j][2] += bb; }
                else { list[j].u += u; list[j].a += a; list[j].b += bb; }
            }
            if (slope) (*slope)[v][i] = sl;
            if (loss && !mode) (*loss)[v][i] = hi * std::min(plus, minus);
            for (uint32_t s = 0; s < before; s++) { list[s].u += more[s][0]; list[s].a += more[s][1]; list[s].b += more[s][2]; }
            out.peak = std::max(out.peak, list.size());
            if (list.size() > 2 * width && i + 1 < count) { prune(position); reindex(); }
        }
        prune(count);
        size_t kept = 0;
        for (const Signed& s : list) if (bool(s.key & M.close[v]) == bool(fired[v])) { list[kept] = s; list[kept++].key &= ~M.close[v]; }
        list.resize(kept);
    }
    for (const Signed& s : list) if (!(s.key & 1)) { out.V += s.u; out.a += s.a; out.b += s.b; }
    out.V += out.E;
    return out;
}

// branch MODEL_HI JOBS bits sets states rel cycles k nodes      JOBS line: id w Lc(lo) Uc(hi) Uw(hi) count detectors...
// output: id tK3 | t cert V E a/b peak ... | corner lower bound of T | seconds
int main(int argc, char** argv) {
    if (argc < 10) return 2;
    std::fesetround(FE_UPWARD);
    const Model M(argv[1]); std::ifstream jobs(argv[2]);
    const int bits = atoi(argv[3]), sets = atoi(argv[4]); const size_t states = atol(argv[5]); const double rel = atof(argv[6]); const int cycles = atoi(argv[7]);
    const double k = atof(argv[8]), shrink = (1 / (k * k)) * (1 - 1e-12); const int nodes = atoi(argv[9]);
    for (std::string line; std::getline(jobs, line);) {
        std::istringstream row(line); std::string id; int w, count; double Lc, Uc, Uw;
        if (!(row >> id >> w >> Lc >> Uc >> Uw >> count)) continue;
        std::vector<char> fired(M.n, 0);
        for (int j = 0, v; j < count; j++) { if (!(row >> v) || v < 0 || v >= M.n) return 2; fired[M.position[v]] = 1; }
        const double t0 = seconds();
        std::vector<Relaxation> R; std::mt19937 gen(1);
        while (int(R.size()) < sets) {
            R.emplace_back(M, fired); std::vector<int> f;
            for (int v = 0; v < M.n; v++) if (fired[v]) f.push_back(v);
            std::shuffle(f.begin(), f.end(), gen);
            for (int v : f) R.back().extend(v, 9);
            R.back().grow(bits, 4, 100, gen);
        }
        for (Relaxation& x : R) for (int c = 0; c < cycles; c++) { x.masks(); x.sweep(); x.shrink(bits - 2, 1e-4); x.grow(bits, 2, 200, gen); }
        for (Relaxation& x : R) { x.masks(); x.weighted = true; x.sweep(); }
        const double t1 = seconds(), tk3 = Uw / Lc; double low = 0;
        using Fix = std::vector<std::vector<char>>; using Num = std::vector<std::vector<double>>;
        struct Node { Fix fix; double ub, t; int v = -1, i = -1; };
        auto eval = [&](Node& n, double t, int passes) {
            Num slope(M.n), loss(M.n);
            for (int p = 0; p < passes; p++) {
                const Out o = pair(M, fired, R, states, rel * std::max(Uw, Lc), t, w, shrink, &slope, &n.fix, &loss);
                n.ub = std::min(n.ub, t + (o.V >= 0 ? o.V / Lc : o.V / Uc));
                if (!(o.a > 0 && o.b > 0)) break;
                t = o.a / o.b;
            }
            n.t = t; double top = 0; n.v = -1;
            for (int v = 0; v < M.n; v++) for (size_t i = 0; i < loss[v].size(); i++) if (loss[v][i] > top) { top = loss[v][i]; n.v = v; n.i = int(i); }
            Model C = M;
            for (int v = 0; v < M.n; v++) for (size_t i = 0; i < C.flips[v].size(); i++) if (n.fix[v][i] == 2 || (!n.fix[v][i] && slope[v][i] <= 0)) C.flips[v][i].odds = -((-C.flips[v][i].odds) * shrink);
            const Result r = forward(C, fired, R, states, rel * std::max(Uw, Lc));
            low = std::max(low, -(-(r.z[w] * LOWER) / (r.z[1 - w] + r.charge[1 - w])));
        };
        Node root; root.ub = tk3; root.fix.resize(M.n); for (int v = 0; v < M.n; v++) root.fix[v].assign(M.flips[v].size(), 0);
        eval(root, std::min(std::sqrt(tk3 / k), tk3), 3);
        std::vector<Node> leaf{root};
        std::printf("%s %.6g | %.9g", id.c_str(), tk3, root.ub);
        for (int n = 1; n + 1 < nodes; n += 2) {
            size_t b = 0; for (size_t i = 1; i < leaf.size(); i++) if (leaf[i].ub > leaf[b].ub) b = i;
            if (leaf[b].ub <= 1 || leaf[b].v < 0 || leaf[b].ub < low * 1.02) break;
            Node c0 = leaf[b], c1 = leaf[b]; const int v = c0.v, i = c0.i; const double t = c0.t;
            c0.fix[v][i] = 1; c1.fix[v][i] = 2; eval(c0, t, 2); eval(c1, t, 2);
            leaf[b] = c0; leaf.push_back(c1);
            double ub = 0; for (const Node& x : leaf) ub = std::max(ub, x.ub);
            std::printf(" %.9g", ub);
        }
        std::printf(" | corner %.12g | %.2f %.2f\n", low, t1 - t0, seconds() - t1); std::fflush(stdout);
    }
}
