// Class masses Z_0, Z_1 of a full detector error model (mechanisms may touch any number of detectors),
// enclosed with directed rounding.
//
// Every mechanism e has odds r_e = p_e / (1 - p_e) and Z_l is the sum over all fault sets with the observed
// syndrome and logical value l of the product of their odds. Detectors are closed in a fixed order; the state is
// the parity of every open detector and the logical value. All terms are non-negative, so a pass with every
// operation rounded down (up) returns a lower (upper) bound of the exact value. Single precision is enough, because
// the relative width stays near 1e-4; underflow is safe, because it is rounded in the same direction. The table
// starts at 2^60 instead of 1 only to keep small entries out of the slow subnormal range.
//
// usage: full_frontier MODEL JOBS
// MODEL: "detectors mechanisms", the order, then per mechanism "obs p k d_1 ... d_k"
// JOBS:  per line "id scale direction count fired... upcount ups... downcount downs..."
// (copy of robust-ml-trial/full_frontier.cpp with a rescaling after each detector, for ten-cycle hardware models)
//        direction -1 rounds every operation down, +1 rounds it up
//        with both lists empty all odds are multiplied by scale; otherwise the odds of the mechanisms in ups are
//        multiplied by scale, those in downs divided by scale, and the others unchanged
// output: "id Z_0 Z_1" in hexadecimal floating point
#include <algorithm>
#include <cfenv>
#include <cstdint>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <sys/mman.h>
#include <vector>

struct Mech { int obs; double p; std::vector<int> at; };   // positions in the order, ascending

// One buffer of fixed capacity in huge pages; `size` entries are in use.
struct Table {
    float* data;
    uint64_t size = 0;
    explicit Table(int bits) {
        const uint64_t bytes = std::max((uint64_t)4 << bits, (uint64_t)1 << 21);
        data = static_cast<float*>(std::aligned_alloc((size_t)1 << 21, bytes));
        if (!data) { std::cerr << "out of memory\n"; std::exit(2); }
        madvise(data, bytes, MADV_HUGEPAGE);
    }
    void grow() { std::fill_n(data + size, size, 0.0f); size *= 2; }
};

// Apply all mechanisms of one step in place: t[j], t[j ^ f] <- t[j] + r t[j ^ f], t[j ^ f] + r t[j].
// Rows of sixteen entries are combined inside small sub-cubes, so that a step needs one sweep over memory.
static void run_step(Table& t, const std::vector<std::pair<uint64_t, float>>& flips) {
    if (t.size < 16) {
        for (auto [f, r] : flips)
            for (uint64_t j = 0; j < t.size; j++)
                if ((j ^ f) > j) { float x = t.data[j], y = t.data[j ^ f]; t.data[j] = __builtin_fmaf(r, y, x); t.data[j ^ f] = __builtin_fmaf(r, x, y); }
        return;
    }
    const uint64_t rows = t.size / 16;
    uint64_t used = 0;
    for (auto& f : flips) used |= f.first >> 4;
    const uint64_t rest = (rows - 1) & ~used, cube = (uint64_t)1 << __builtin_popcountll(used);
    std::vector<uint64_t> offset(cube);
    for (uint64_t c = 0; c < cube; c++) offset[c] = _pdep_u64(c, used);
    struct Op { uint64_t f, top; __m512i perm; __m512 r; };
    std::vector<Op> ops;
    for (auto [f, r] : flips) {
        alignas(64) int idx[16];
        for (int i = 0; i < 16; i++) idx[i] = i ^ (int)(f & 15);
        uint64_t h = _pext_u64(f >> 4, used);
        ops.push_back({h, h ? (uint64_t)1 << (63 - __builtin_clzll(h)) : 0, _mm512_load_si512(idx), _mm512_set1_ps(r)});
    }
    std::vector<__m512> b(cube);
    const uint64_t groups = (uint64_t)1 << __builtin_popcountll(rest);
    for (uint64_t g = 0; g < groups; g++) {
        float* base = t.data + 16 * _pdep_u64(g, rest);
        for (uint64_t c = 0; c < cube; c++) b[c] = _mm512_load_ps(base + 16 * offset[c]);
        for (const Op& o : ops) {
            if (!o.top) {
                for (uint64_t c = 0; c < cube; c++) b[c] = _mm512_fmadd_ps(o.r, _mm512_permutexvar_ps(o.perm, b[c]), b[c]);
                continue;
            }
            for (uint64_t hi = 0; hi < cube; hi += 2 * o.top)
                for (uint64_t c = hi; c < hi + o.top; c++) {
                    __m512 x = b[c], y = b[c ^ o.f];
                    b[c] = _mm512_fmadd_ps(o.r, _mm512_permutexvar_ps(o.perm, y), x);
                    b[c ^ o.f] = _mm512_fmadd_ps(o.r, _mm512_permutexvar_ps(o.perm, x), y);
                }
        }
        for (uint64_t c = 0; c < cube; c++) _mm512_store_ps(base + 16 * offset[c], b[c]);
    }
}

int main(int argc, char** argv) {
    if (argc < 3) { std::cerr << "usage: full_frontier MODEL JOBS\n"; return 2; }
    std::ifstream in(argv[1]), jobs(argv[2]);
    int n, m;
    if (!(in >> n >> m) || !jobs) { std::cerr << "cannot read the input\n"; return 2; }
    std::map<int, int> position;
    for (int i = 0, v; i < n; i++) { in >> v; position[v] = i; }
    std::vector<Mech> mechs(m);
    std::vector<std::vector<int>> step(n);
    for (int i = 0; i < m; i++) {
        int k; std::string p;
        if (!(in >> mechs[i].obs >> p >> k) || k < 1) { std::cerr << "bad mechanism\n"; return 2; }
        mechs[i].p = std::stod(p);
        for (int j = 0, v; j < k; j++) { in >> v; mechs[i].at.push_back(position.at(v)); }
        std::sort(mechs[i].at.begin(), mechs[i].at.end());
        step[mechs[i].at[0]].push_back(i);
    }
    int bits = 1;                                           // state bits at the widest point
    {
        std::vector<char> seen(n, 0);
        for (int v = 0, now = 1; v < n; v++, now--) {
            auto visit = [&](int u) { if (!seen[u]) { seen[u] = 1; now++; } };
            visit(v);
            for (int e : step[v]) for (int u : mechs[e].at) visit(u);
            bits = std::max(bits, now);
        }
    }
    Table table(bits), next(bits);
    for (std::string line; std::getline(jobs, line);) {
        std::istringstream job(line);
        std::string id; double scale; int direction, count;
        if (!(job >> id >> scale >> direction >> count)) continue;
        std::vector<char> fired(n, 0);
        for (int v; count-- > 0 && job >> v;) fired[position.at(v)] = 1;
        std::vector<int> mode(m, 0);
        bool listed = false;
        for (int sign : {1, -1}) {
            job >> count;
            for (int e; count-- > 0 && job >> e;) { mode[e] = sign; listed = true; }
        }
        std::fesetround(direction < 0 ? FE_DOWNWARD : FE_UPWARD);
        const int away = direction < 0 ? FE_UPWARD : FE_DOWNWARD, toward = std::fegetround();
        std::vector<float> odds(m);
        for (int i = 0; i < m; i++) {
            std::fesetround(away);
            volatile double q = 1 - mechs[i].p;
            std::fesetround(toward);
            volatile double r = mechs[i].p / q;
            if (!listed || mode[i] > 0) r = r * scale;
            else if (mode[i] < 0) r = r / scale;
            volatile float narrow = r;                      // rounded in the same direction
            odds[i] = narrow;
        }
        std::vector<int> open;                              // open[i] owns state bit i + 1; bit 0 is the logical value
        table.size = 2;
        table.data[0] = 0x1p60f;
        int ex = 60; float scale_next = 1;
        table.data[1] = 0;
        auto bit = [&](int v) {
            auto it = std::find(open.begin(), open.end(), v);
            int i = int(it - open.begin()) + 1;
            if (it == open.end()) { open.push_back(v); table.grow(); }
            return i;
        };
        for (int v = 0; v < n; v++) {
            bit(v);
            // Mechanisms on detectors that are already open come first, while the table is still smaller.
            auto unopened = [&](int e) {
                return std::count_if(mechs[e].at.begin(), mechs[e].at.end(),
                                     [&](int u) { return std::find(open.begin(), open.end(), u) == open.end(); });
            };
            for (std::vector<int> left = step[v]; !left.empty();) {
                const int next_one = *std::min_element(left.begin(), left.end(), [&](int a, int b) { return unopened(a) < unopened(b); });
                for (int u : mechs[next_one].at) bit(u);
                std::vector<std::pair<uint64_t, float>> flips;
                std::vector<int> later;
                for (int e : left) {
                    if (unopened(e)) { later.push_back(e); continue; }
                    uint64_t f = mechs[e].obs;
                    for (int u : mechs[e].at) f |= (uint64_t)1 << bit(u);
                    flips.push_back({f, odds[e]});
                }
                run_step(table, flips);
                left.swap(later);
            }
            const int s = bit(v);
            const uint64_t half = (uint64_t)1 << s, want = fired[v] ? half : 0;
            next.size = table.size / 2;
            // Long shots have tiny weights: the table is multiplied by a power of two (exact) before it leaves the range of floats.
            const __m512 by = _mm512_set1_ps(scale_next);
            __m512 high = _mm512_setzero_ps(); float top = 0;
            if (half >= 16) for (uint64_t hi = 0; hi < next.size; hi += half) for (uint64_t j = 0; j < half; j += 16) {
                const __m512 x = _mm512_mul_ps(by, _mm512_load_ps(table.data + 2 * hi + want + j));
                high = _mm512_max_ps(high, x); _mm512_store_ps(next.data + hi + j, x);
            }
            else for (uint64_t hi = 0; hi < next.size; hi += half) for (uint64_t j = 0; j < half; j++) { next.data[hi + j] = table.data[2 * hi + want + j] * scale_next; top = std::max(top, next.data[hi + j]); }
            top = std::max(top, _mm512_reduce_max_ps(high));
            if (scale_next != 1) ex += 60;
            scale_next = top > 0 && top < 0x1p20f ? 0x1p60f : 1;
            std::swap(table, next);
            open.erase(open.begin() + s - 1);
        }
        std::fesetround(FE_TONEAREST);
        std::printf("%s %a %a\n", id.c_str(), std::ldexp((double)table.data[0], -ex), std::ldexp((double)table.data[1], -ex));
        std::fflush(stdout);
    }
}
