// Class weights Z_0, Z_1 of a detector error model by a pruned forward recursion, with a bound on what is lost.
//
// Forward: mechanisms in order, equal parity states merged, a detector is tested once no later mechanism touches it.
// Bound: a dropped state (or a child that is never created) of mass m can add at most m * g to a class, where g comes
// from a backward recursion that tracks only some parities. The parity of detector u is tracked from step start[u]
// on; before that the larger of its two values is used. Both only increase g. Several sets, the smallest g counts.
// A decision is certified if the kept mass of one class exceeds the kept mass plus the charge of the other.
// Rounding: every operation is rounded up, so table entries, charges and upper bounds are safe. A kept mass is too
// large by a relative error below MARGIN, which is removed before it is used as a lower bound.
//
// Which parities to track (sampling), how far to prune and the sequence of stages only affect time and tightness.
// The method is proven in exact arithmetic in lean/QecCert/PrunedMass.lean; this program and its rounding are not.

#include "common.h"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <functional>
#include <numeric>
#include <random>
#include <vector>

namespace qecref {
namespace {

using Key = Wide;
using Table = std::vector<float>;
constexpr double MARGIN = 1e-9;                               // far above the relative error of any mass, see MAX_MECHANISMS
constexpr int MAX_MECHANISMS = 500000;                        // at most 5 roundings each: 500000 * 5 * 2^-52 < MARGIN
constexpr int SLOTS = 128, SEGMENT = 16, KEEP = 3, MAX_SETS = 4, SPARE_BITS = 2;

U pext(Key x, Key mask) {
    const U low = U(mask), high = U(mask >> 64), r = extract(U(x), low);
    return high ? r | extract(U(x >> 64), high) << ones(low) : r;
}
Key pdep(U x, Key mask) {
    const U low = U(mask), high = U(mask >> 64);
    return Key(deposit(x, low)) | (high ? Key(deposit(x >> ones(low), high)) << 64 : Key(0));
}
double seconds() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

struct Flip { Key mask; float r; double odds; };
struct Model {
    int n = 0;
    std::vector<std::vector<Flip>> flips;                     // by step; step v ends with the test of detector v
    std::vector<Key> open, close;                             // slots in use during step v; slot of detector v
    std::vector<std::array<int, SLOTS>> owner;                // detector of each slot during step v
    std::vector<int> from;                                    // step in which a detector is opened

    // Detectors are numbered in the order in which they are tested.
    Model(int detectors, int mechanisms, const uint8_t* logical, const double* p, const int32_t* begin, const int32_t* at) : n(detectors) {
        if (n < 1) throw Error("the model has no detectors");
        if (mechanisms > MAX_MECHANISMS) throw Error("too many mechanisms for the guaranteed accuracy");
        struct Mech { int obs; double p; std::vector<int> at; };
        std::vector<std::vector<Mech>> first(n);
        from.resize(n);
        std::iota(from.begin(), from.end(), 0);
        for (int i = 0; i < mechanisms; i++) {
            const std::string name = "mechanism " + std::to_string(i);
            Mech e{logical[i], p[i], {at + begin[i], at + begin[i + 1]}};
            if (e.at.empty() || e.obs > 1 || !(e.p > 0 && e.p < 1)) throw Error("bad " + name);
            std::sort(e.at.begin(), e.at.end());
            if (e.at.front() < 0 || e.at.back() >= n) throw Error("bad detector in " + name);
            if (std::adjacent_find(e.at.begin(), e.at.end()) != e.at.end()) throw Error("repeated detector in " + name);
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
                if (s == SLOTS) throw Error("more than 127 detectors are open at the same time: the code distance is too large for this program, or the detectors are in a bad order");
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

// Calls g with the constant f % 16.
template <class G> void with_low_bits(U f, G g) {
    switch (f & 15) {
#define CASE(i) case i: g(std::integral_constant<int, i>()); break;
        CASE(0) CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14) CASE(15)
#undef CASE
    }
}

// d[y] = s[y] + r s[y ^ f]
void apply(const float* s, float* d, size_t size, U f, float r) {
    if (size < 16) { for (size_t y = 0; y < size; y++) d[y] = s[y] + r * s[y ^ f]; return; }
    const U high = f & ~U(15);
    with_low_bits(f, [&](auto low) {
        const Vec odds = all(r);
        for (size_t y = 0; y < size; y += 16) store(d + y, load(s + y) + odds * exchange<low>(load(s + (y ^ high))));
    });
}

// d[y] = max over c of a[c] s[y] + r b[c] s[y ^ f]
void apply_max(const float* s, float* d, size_t size, U f, float r, const float* a, const float* b, int m) {
    if (size < 16) {
        for (size_t y = 0; y < size; y++) { float g = 0; for (int c = 0; c < m; c++) g = std::max(g, s[y] * a[c] + r * s[y ^ f] * b[c]); d[y] = g; }
        return;
    }
    const U high = f & ~U(15);
    with_low_bits(f, [&](auto low) {
        for (size_t y = 0; y < size; y += 16) {
            const Vec A = load(s + y), B = all(r) * exchange<low>(load(s + (y ^ high)));
            Vec g{};
            for (int c = 0; c < m; c++) { const Vec other = B * all(b[c]); g = max(g, A * all(a[c]) + other); }
            store(d + y, g);
        }
    });
}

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
        const float i0 = 1 / a0, i1 = 1 / a1;                 // rounded up
        for (size_t h = 0; h < x.size(); h += 2 * q) for (size_t y = h; y < h + q; y++) x[y] = x[y + q] = std::max(x[y] * i0, x[y + q] * i1);
        w[u] = {a0, a1};
    }
    // One mechanism: new weights w' (free choice), then T'(y) = max over patterns b of [T(y) w(b) + r T(y^a) w(b^B)] / w'(b).
    void flip(int v, int i, Table& t) {
        const Key Q = mask[v]; const auto& F = M.flips[v];
        const U a = pext(F[i].mask & Q, Q); const float r = F[i].r; const size_t size = t.size();
        int us[16], k = 0; double rr = 1;
        for (int b = 1; b < SLOTS; b++) if ((F[i].mask & ~Q) >> b & 1) { const int u = M.owner[v][b]; const float lo = std::min(w[u][0], w[u][1]); if (lo < 1) { if (k == 8) throw Error("a mechanism flips too many detectors"); us[k++] = u; rr *= lo; } }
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
        apply_max(t.data(), spare.data(), size, a, r, al, be, m); t.swap(spare);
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
                const U z = pext(pdep(y, have) & common, Q); U best = z;
                for (U q : sub) if (P[z | q] > P[best]) best = z | q;
                b[best] += a[y];
            }
            front[v] = b;
            spare.resize(size);
            for (const Flip& f : M.flips[v]) { const U g = pext(f.mask & Q, Q); if (g) { apply(b.data(), spare.data(), size, g, f.r); b.swap(spare); } }
            const U own = pext(M.close[v] & Q, Q), want = fired[v] ? own : 0;
            have = Q & ~M.close[v]; a.assign(size_t(1) << ones(have), 0.f); float top = 0;
            for (size_t y = 0; y < size; y++) if ((y & own) == want) { const U z = pext(pdep(y, Q) & have, have); a[z] = b[y]; top = std::max(top, b[y]); }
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
            { const Table& f = front[v]; for (size_t y = 0; y < f.size(); y++) if (f[y] > 0) a[pext(pdep(y, was[v]) & Q, Q)] += f[y]; front[v].clear(); front[v].shrink_to_fit(); }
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

int LOSER=-1; int LOWDIV=4; std::vector<double> FLOORS; struct Result { double z[2] = {0, 0}, charge[2] = {0, 0}; size_t peak = 0; };

Result forward(const Model& M, const std::vector<char>& fired, std::vector<Relaxation>& R, size_t width, double floor0) {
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
            for (size_t i = 0; i < list.size(); i++) { g[i] = bounds(list[i].q, list[i].key); score[i] = list[i].mass * (LOSER<0 ? std::max(g[i][0], g[i][1]) : g[i][LOSER]); }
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
        prune(count); FLOORS[v]=floor;
        size_t kept = 0;
        for (const State& s : list) if (bool(s.key & M.close[v]) == bool(fired[v])) { list[kept] = s; list[kept++].key &= ~M.close[v]; }
        list.resize(kept);
    }
    for (const State& s : list) out.z[int(s.key & 1)] += s.mass;
    return out;
}

struct Stage { int bits, sets; size_t states; double prune; int cycles; };

// Both must hold on every machine, whatever the compiler did.
void check_rounding() {
    volatile double one = 1, tiny = 0x1p-80, small = 0x1p-1074, half = 0.5;
    volatile float onef = 1, tinyf = 0x1p-40f;
    if (!(one + tiny > 1) || !(small * half > 0) || !(onef + tinyf > 1)) throw Error("this machine does not round upwards");
    alignas(64) float x[16], y[16];
    for (float& v : x) v = onef;
    apply(x, y, 16, 3, tinyf);
    for (float v : y) if (!(v > 1)) throw Error("the vector unit does not round upwards");
}

struct Outcome { double mass[2], charge[2]; int certified, stage; double time; };

Outcome certify(const Model& M, const std::vector<char>& fired, const std::vector<Stage>& stages) {
    std::vector<Relaxation> R;
    std::mt19937 gen(1);
    Result r;
    Outcome out{};
    const double begin = seconds();
    double guess = 0;                                         // of the larger class weight, sets the pruning level
    for (const Stage& g : stages) {
        for (Relaxation& x : R) { x.weighted = false; x.grow(g.bits, 2, 100, gen); }
        while (int(R.size()) < g.sets) {
            R.emplace_back(M, fired);
            std::vector<int> f;
            for (int v = 0; v < M.n; v++) if (fired[v]) f.push_back(v);
            std::shuffle(f.begin(), f.end(), gen);
            for (int v : f) R.back().extend(v, 9);
            R.back().grow(g.bits, 4, 100, gen);
        }
        for (Relaxation& x : R) for (int c = 0; c < g.cycles; c++) { x.masks(); x.sweep(); x.shrink(g.bits - SPARE_BITS, 1e-4); x.grow(g.bits, 2, 200, gen); }
        for (Relaxation& x : R) { x.masks(); x.weighted = true; x.sweep(); }
        if (!guess) {
            guess = 1e300;
            for (Relaxation& x : R) guess = std::min(guess, std::max(x.total[0], x.total[1]));
            guess *= 1e-1;
        }
        r = forward(M, fired, R, g.states, guess * g.prune);
        guess = std::max(r.z[0], r.z[1]);
        out.stage++;
        const int best = r.z[1] > r.z[0];
        const double other = r.z[1 - best] + r.charge[1 - best];
        const double low = -((-r.z[best]) * (1 - MARGIN));    // rounded down
        if (r.z[best] > 1e-250 && low > other * (1 + MARGIN)) { out.certified = 1; break; }
        if (g.bits >= 18 && other > 300 * r.z[best]) break;   // out of reach of the next stage
    }
    for (int l : {0, 1}) { out.mass[l] = r.z[l]; out.charge[l] = r.charge[l]; }
    out.time = seconds() - begin;
    return out;
}



}}
using namespace qecref;
#include <cstdio>
#include <fstream>
#include <iostream>
// hints MODEL SHOTS : advice for the Lean checker. model: "n m" then "obs p k dets", shots: "id loser k fired"
static std::string num(double x){int e;double f=std::frexp(x,&e);char b[80];long long k=(long long)std::ldexp(f,53);int sh=896+e-53;if(sh<0||x<=0)return "0 0";snprintf(b,80,"%lld %d",k,sh);return b;}
int main(int c,char**a){ FloatState st(true); check_rounding(); std::ifstream in(a[1]),sh(a[2]); int n,m; in>>n>>m; std::vector<uint8_t> o(m); std::vector<double> p(m); std::vector<int32_t> b{0},at;
 for(int i=0;i<m;i++){int x,k;std::string q;in>>x>>q>>k;o[i]=x;p[i]=atof(q.c_str());while(k--){in>>x;at.push_back(x);}b.push_back(at.size());}
 Model M(n,m,o.data(),p.data(),b.data(),at.data()); FLOORS.assign(n,0);
 struct L{int bits;size_t states;double pr;int cyc;}; std::vector<L> ladder{{9,300,1e-4,0},{12,700,1e-5,0},{14,1500,1e-5,0},{16,4000,1e-6,0},{17,12000,1e-7,1},{18,40000,1e-7,1},{20,150000,1e-8,1},{21,400000,1e-8,1},{22,1000000,1e-9,1}};
 int first=c>3?atoi(a[3]):0,last=c>4?atoi(a[4]):(int)ladder.size()-1; double slack=c>5?atof(a[5]):0.95,eps=c>6?atof(a[6]):0; // eps>0: tight risk limits wanted
 int id,los,k;
 while(sh>>id>>los>>k){std::vector<char> f(n,0);while(k--){int x;sh>>x;f[x]=1;} int w=1-los;bool done=false;
  for(int s=first;s<=last&&!done;s++){ L g=ladder[s]; std::mt19937 gen(1);std::vector<Relaxation> R;R.emplace_back(M,f);std::vector<int> F;for(int v=0;v<n;v++)if(f[v])F.push_back(v);
  std::shuffle(F.begin(),F.end(),gen);for(int v:F)R[0].extend(v,9);R[0].grow(g.bits,4,100,gen);for(int q=0;q<g.cyc;q++){R[0].masks();R[0].sweep();R[0].shrink(g.bits-2,1e-4);R[0].grow(g.bits,2,200,gen);}
  R[0].masks();R[0].sweep();double G=R[0].total[los]*1.0, H=R[0].total[w]; LOSER=w; Result r2=forward(M,f,R,std::max<size_t>(g.states/LOWDIV,64),H*g.pr*3); std::vector<double> lo=FLOORS; double K=r2.z[w];
  LOSER=los; double fl=std::max(K*1e-3/(n*4.0)/std::sqrt(double(g.states)),std::min(G,K)*g.pr*.1); Result r=forward(M,f,R,g.states,fl); std::vector<double> hi=FLOORS;
  double U=r.z[los]+r.charge[los],q=U/K; if(eps>0){double gap=U/(U+K)-r.z[los]/(r.z[los]+K+r2.charge[w]); if(!(gap<=eps)&&s<last) continue;} else if(!(q<slack)) continue; done=true;
  auto bits=[](size_t p){int b=8;while((size_t(1)<<b)<4*p)b++;return b;};
  printf("%d %d %d %d %d %.4g",id,w,s,bits(r.peak),bits(r2.peak),q);
  for(int v=0;v<n;v++){ // parities that stop being tracked before step v: window bit u-v+1
   Key cut=0; for(int u=v;u<n&&u<v+126;u++) if(R[0].start[u]>=v&&M.from[u]<=v) cut|=Key(1)<<(u-v+1); std::string t; if(!cut)t="0"; while(cut){t.insert(t.begin(),char('0'+int(cut%10)));cut/=10;} printf(" %s",t.c_str());}
  for(double x:hi)printf(" %s",num(x).c_str()); for(double x:lo)printf(" %s",num(x).c_str()); puts(""); fflush(stdout);}
  if(!done){printf("%d %d -1\n",id,w);fflush(stdout);} }
}
