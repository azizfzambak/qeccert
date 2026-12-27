// Class masses of a detector error model from a narrow frontier over the few mechanisms that matter for this shot.
//
// 1. A few sweeps of layered min-sum belief propagation, alternately forward and backward in time.
// 2. Only mechanisms whose posterior log-odds against having occurred is below GATE stay; the others are taken as absent.
//    They are ordered by connected component.
// 3. A frontier recursion over them: states with equal open parities and class are merged (masses add) and ranked by mass
//    times the BP estimate that the rest repairs their open parities. At most WIDTH survive.
// 4. Whenever all but a share CUT of the ranked mass sits on one set of open parities, the shot is cut there: the class
//    masses so far are one closed segment, and the next one starts from this single state. The parity of the shot is the
//    parity of the independent segments.
// 5. A segment whose classes are closer than MARGIN (natural log units) and in which WIDTH was reached is run again between
//    its two fixed ends with WIDTH2 and EPS2. A segment in which no state survives is run again too. If that fails, the
//    whole shot is run with GATE2, and if that fails, the BP decision is returned (last output field 2).
//
// The result is an estimate, not a bound. The number of parities that can be open is 63 with Key = uint64_t and 127 with Wide.

#include "common.h"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdlib>
#include <vector>

namespace qecref {
namespace {

int ctz(U k) { return __builtin_ctzll(k); }
int ctz(Wide k) { return U(k) ? ctz(U(k)) : 64 + ctz(U(k >> 64)); }
U fold(U k) { return k; }
U fold(Wide k) { return U(k) ^ U(k >> 64) * 0xD6E8FEB86659FD93u; }
template <class Key> struct State { Key key; double mass; };
constexpr float NEVER = 1e9f;                             // log-odds of the unused places

const std::array<float, 161> softplus_table = [] {        // log(1 + exp(-x)) in steps of 1/16
    std::array<float, 161> t;
    for (int i = 0; i <= 160; i++) t[size_t(i)] = float(std::log1p(std::exp(-i / 16.0)));
    return t;
}();
inline float softplus(float x) { return x >= 10 ? 0.f : softplus_table[size_t(x * 16 + 0.5f)]; }
inline float box(float a, float b) {               // log-odds of the parity of two bits
    const float x = std::fabs(a), y = std::fabs(b);
    const float m = std::min(x, y) + softplus(x + y) - softplus(std::fabs(x - y));
    return (a < 0) != (b < 0) ? -m : m;
}
inline float fast_exp(float x) {                   // relative error below 0.2 %, |x| <= 80
    const float y = x * 1.44269504f, f = std::floor(y), z = y - f;
    const uint32_t u = uint32_t(int(f) + 127) << 23;
    float p; std::memcpy(&p, &u, 4);
    return p * (1.0f + z * (0.6951786f + z * (0.2276f + z * 0.0772f)));
}

struct Model {
    int n, m, edges = 0, widest = 0;                      // widest: vectors of the detector with most mechanisms
    struct Mech { int obs; double p; std::vector<int> at; };
    std::vector<Mech> mech;                               // ordered by first detector, likely ones first
    std::vector<int> first_edge, edge_det;                // edges by mechanism
    std::vector<int> first_at, at_edge;                   // position of every edge in the arrays ordered by detector
    std::vector<float> prior, odds;
    std::vector<int> edge_mech;                           // mechanism of every place in the arrays ordered by detector; m if unused
    // Detectors are numbered in the order of the recursion.
    Model(int detectors, int mechanisms, const uint8_t* logical, const double* p, const int32_t* begin, const int32_t* at) : n(detectors), m(mechanisms) {
        for (int i = 0; i < m; i++) {
            Mech e{logical[i], p[i], {at + begin[i], at + begin[i + 1]}};
            std::sort(e.at.begin(), e.at.end());
            if (e.at.empty() || e.obs > 1 || !(e.p > 0 && e.p < 1) || e.at.front() < 0 || e.at.back() >= n) throw Error("bad mechanism " + std::to_string(i));
            mech.push_back(std::move(e));
        }
        std::stable_sort(mech.begin(), mech.end(), [](const Mech& a, const Mech& b) { return a.at[0] != b.at[0] ? a.at[0] < b.at[0] : a.p > b.p; });
        std::vector<int> degree(n + 1, 0);
        for (const Mech& e : mech) {
            first_edge.push_back(edges);
            for (int v : e.at) { edge_det.push_back(v); degree[v]++; edges++; }
            prior.push_back(float(std::log((1 - e.p) / e.p)));
            odds.push_back(float(e.p / (1 - e.p)));
        }
        first_edge.push_back(edges);
        first_at.assign(n + 1, 0);
        for (int v = 0; v < n; v++) { first_at[v + 1] = first_at[v] + (degree[v] + 15) / 16 * 16; widest = std::max(widest, (degree[v] + 15) / 16); }
        std::vector<int> next(first_at.begin(), first_at.end() - 1);
        for (int v : edge_det) at_edge.push_back(next[v]++);
        edge_mech.assign(first_at[n] + 16, m);
        for (int i = 0; i < m; i++) for (int k = first_edge[i]; k < first_edge[i + 1]; k++) edge_mech[at_edge[k]] = i;
    }
};

struct Settings { int sweeps; float scale, damping, gate; size_t width; double eps, cut, margin; size_t width2; double eps2; float gate2; };

template <class Key> class Decoder {
    using State = qecref::State<Key>;
    const Model& g;
    std::vector<float> r, posterior;                         // detector->mechanism messages by detector; log-odds against each mechanism
    std::vector<int> active, ordered, root, count, last;
    std::vector<signed char> slot;
    struct Step { Key flip, close, want; double odds; int factor; };
    std::vector<Step> steps;
    std::vector<double> after;                            // odds that the later mechanisms flip a parity, per kept edge
    std::vector<signed char> after_slot;
    std::vector<float> chain;
    struct Segment { int from, to; Key key, want, end; double z[2]; bool full, ok; std::array<double, 8 * sizeof(Key)> factor; };
    std::vector<Segment> segments;
    std::vector<State> list;
    std::vector<double> score;
    std::vector<uint32_t> stamp, place;
    uint32_t now = 0;
public:
    bool narrow = false;                                  // the last failure was a lack of bits in Key
    explicit Decoder(const Model& g) : g(g), r(g.first_at[g.n]), posterior(g.m + 16, NEVER), root(g.n), count(g.n), last(g.n), slot(g.n), chain(g.n),
                                       stamp(1 << 14, 0), place(1 << 14) {}

    void propagate(const uint8_t* fired, int sweeps, float scale, float damping) {
        std::copy(g.prior.begin(), g.prior.end(), posterior.begin());      // the unused places stay at NEVER
        std::fill(r.begin(), r.end(), 0.f);
        std::vector<Vec> x(g.widest);
        for (int it = 0; it < sweeps; it++) {
            const float keep = it ? damping : 0.f, take = 1 - keep;
            for (int step = 0; step < g.n; step++) {
                const int v = it % 2 ? g.n - 1 - step : step, a = g.first_at[v], b = g.first_at[v + 1];
                Vec m1 = all(NEVER), m2 = m1;             // two smallest magnitudes
                Int s{};
                for (int k = a, j = 0; k < b; k += 16, j++) {
                    float q[16];
                    for (int i = 0; i < 16; i++) q[i] = posterior[g.edge_mech[k + i]];
                    x[j] = load(q) - load(&r[k]);
                    const Vec y = Vec(Int(x[j]) & 0x7fffffff);
                    s ^= Int(x[j]);
                    m2 = min(m2, max(m1, y));
                    m1 = min(m1, y);
                }
                float a1 = NEVER, a2 = NEVER;
                int32_t sign = 0;
                for (int i = 0; i < 16; i++) {
                    a2 = std::min(a2, std::min(m2[i], std::max(a1, m1[i])));
                    a1 = std::min(a1, m1[i]);
                    sign ^= s[i];
                }
                const Int total = Int{} + int32_t((uint32_t(sign) & 0x80000000u) ^ (fired[v] ? 0x80000000u : 0u));
                const Vec v0 = all(a1), v1 = all(std::min(a1, 30.f) * scale), v2 = all(std::min(a2, 30.f) * scale);
                for (int k = a, j = 0; k < b; k += 16, j++) {
                    const Int bits = Int(x[j]), sign_of = bits & int32_t(0x80000000);
                    Vec l = Vec(bits & 0x7fffffff) <= v0 ? v2 : v1;
                    l = Vec(Int(l) ^ total ^ sign_of);
                    if (keep != 0) l = l * take + load(&r[k]) * keep;
                    store(&r[k], l);
                    const Vec p = x[j] + l;
                    for (int i = 0; i < 16; i++) posterior[g.edge_mech[k + i]] = p[i];
                }
            }
        }
    }

    // Kept mechanisms, their order, bits and look-ahead odds. False if a fired detector is left without mechanism.
    bool prepare(const uint8_t* fired, float gate) {
        active.clear();
        for (int i = 0; i < g.m; i++) if (posterior[i] < gate) active.push_back(i);
        for (int v = 0; v < g.n; v++) root[v] = v;
        auto find = [&](int v) { while (root[v] != v) v = root[v] = root[root[v]]; return v; };
        for (int i : active) {
            int a = find(g.mech[i].at[0]);
            for (int v : g.mech[i].at) { const int b = find(v); if (b < a) { root[a] = b; a = b; } else root[b] = a; }
        }
        std::fill(count.begin(), count.end(), 0);
        for (int i : active) count[find(g.mech[i].at[0])]++;
        for (int v = 0, sum = 0; v < g.n; v++) { const int c = count[v]; count[v] = sum; sum += c; }
        ordered.resize(active.size());
        for (int i : active) ordered[count[find(g.mech[i].at[0])]++] = i;
        active.swap(ordered);

        std::fill(last.begin(), last.end(), -1);
        int edges = 0;
        for (size_t a = 0; a < active.size(); a++) for (int v : g.mech[active[a]].at) { last[v] = int(a); edges++; }
        for (int v = 0; v < g.n; v++) if (fired[v] && last[v] < 0) return false;
        std::fill(chain.begin(), chain.end(), 30.f);      // log-odds that the later mechanisms leave the parity alone
        std::fill(slot.begin(), slot.end(), -1);
        after.resize(size_t(edges)); after_slot.resize(size_t(edges));
        steps.resize(active.size());
        for (size_t a = active.size(); a-- > 0;) {
            const int e = active[a];
            for (int k = g.first_edge[e + 1]; k-- > g.first_edge[e];) {
                float& b = chain[g.edge_det[k]];
                after[--edges] = double(fast_exp(-b));
                b = box(b, posterior[e] - r[g.at_edge[k]]);
            }
            steps[a].factor = edges;
        }
        Key used = 1;
        for (size_t a = 0; a < active.size(); a++) {
            const int e = active[a];
            Step& s = steps[a];
            s.flip = Key(g.mech[e].obs); s.close = s.want = 0; s.odds = g.odds[e];
            int f = s.factor;
            for (int k = g.first_edge[e]; k < g.first_edge[e + 1]; k++, f++) {
                const int v = g.edge_det[k];
                if (slot[v] < 0) {
                    if (!Key(~used)) { narrow = true; return false; }
                    slot[v] = static_cast<signed char>(ctz(Key(~used)));
                    used |= Key(1) << slot[v];
                    if (fired[v]) s.want |= Key(1) << slot[v];
                }
                s.flip |= Key(1) << slot[v];
                after_slot[f] = slot[v];
                if (last[v] == int(a)) s.close |= Key(1) << slot[v];
            }
            used &= ~s.close;
        }
        return true;
    }

    // Runs one segment from its start. With a CUT it stops at the first cut, otherwise at its known end.
    void run(Segment& seg, size_t width, double eps, double cut) {
        auto index = [&](Key k, uint32_t fresh) {
            uint32_t h = uint32_t(fold(k) * 0x9E3779B97F4A7C15u >> 50);
            while (stamp[h] == now && list[place[h]].key != k) h = (h + 1) & ((1 << 14) - 1);
            if (stamp[h] != now) { stamp[h] = now; place[h] = fresh; }
            return place[h];
        };
        std::array<double, 8 * sizeof(Key)> factor = seg.factor;
        Key want = seg.want;
        seg.full = seg.ok = false;
        const int end = cut > 0 ? int(steps.size()) : seg.to;
        list.assign(1, {seg.key, 1.0});
        now++; index(seg.key, 0);
        double total = 0; size_t top = 0;
        int waited = 0;                                   // closings since the last pruning
        auto prune = [&] {
            const size_t size = list.size();
            score.resize(size);
            double best = 0;
            for (size_t i = 0; i < size; i++) {
                double s = list[i].mass;
                for (Key b = (list[i].key ^ want) & ~Key(1); b; b &= b - 1) s *= factor[size_t(ctz(b))];
                score[i] = s; best = std::max(best, s);
            }
            double floor = best * eps;
            if (size > width) {
                // Threshold from a histogram in steps of a factor 2^(1/8) at most: at most `width` states stay.
                uint16_t bin[256] = {};
                auto rank = [&](double x) {
                    uint64_t u, t;
                    std::memcpy(&u, &x, 8); std::memcpy(&t, &best, 8);
                    return std::min<uint64_t>((t >> 49) - (u >> 49), 255);
                };
                for (size_t i = 0; i < size; i++) bin[rank(score[i])]++;
                size_t sum = 0; uint64_t r = 0;
                while (r < 256 && sum + bin[r] <= width) sum += bin[r++];
                uint64_t t; std::memcpy(&t, &best, 8);
                const uint64_t u = ((t >> 49) - r + 1) << 49;
                double edge; std::memcpy(&edge, &u, 8);
                if (edge > floor) { floor = std::nextafter(edge, 0.0); seg.full = true; }
            }
            size_t kept = 0;
            total = 0; best = -1;
            for (size_t i = 0; i < size; i++) if (score[i] > floor) {
                if (score[i] > best) { best = score[i]; top = kept; }
                total += score[i]; score[kept] = score[i]; list[kept++] = list[i];
            }
            list.resize(kept);
            now++;
            for (uint32_t i = 0; i < kept; i++) index(list[i].key, i);
        };
        for (int a = seg.from; a < end; a++) {
            const Step& s = steps[size_t(a)];
            want |= s.want;
            const int f_end = a + 1 < int(steps.size()) ? steps[size_t(a) + 1].factor : int(after.size());
            for (int f = s.factor; f < f_end; f++) factor[size_t(after_slot[size_t(f)])] = after[size_t(f)];
            const uint32_t size = uint32_t(list.size());
            for (uint32_t i = 0; i < size; i++) {
                const Key other = list[i].key ^ s.flip;
                const uint32_t j = index(other, uint32_t(list.size()));
                if (j == list.size()) list.push_back({other, s.odds * list[i].mass});
                else if (j < size && i < j) {
                    const double x = list[i].mass, y = list[j].mass;
                    list[i].mass = x + s.odds * y; list[j].mass = y + s.odds * x;
                }
            }
            if (s.close) {
                size_t kept = 0;
                for (const State& q : list) if (!((q.key ^ want) & s.close)) list[kept++] = {q.key & ~s.close, q.mass};
                list.resize(kept);
                want &= ~s.close;
                if (!kept) { seg.to = a + 1; return; }
                if (kept > 16 && kept <= width && ++waited < 3 && a + 1 < end) {
                    now++;
                    for (uint32_t i = 0; i < kept; i++) index(list[i].key, i);
                    continue;
                }
                waited = 0;
                prune();
                if (list.empty()) { seg.to = a + 1; return; }
                if (cut > 0) {
                    const Key key = list[top].key >> 1;
                    double z[2] = {0, 0}, share = 0;
                    for (size_t i = 0; i < list.size(); i++) if (list[i].key >> 1 == key) { share += score[i]; z[list[i].key & 1] += list[i].mass; }
                    if (share >= (1 - cut) * total || a + 1 == end) {
                        seg.to = a + 1; seg.end = key << 1; seg.ok = true; seg.z[0] = z[0]; seg.z[1] = z[1];
                        next_want = want; next_factor = factor;
                        return;
                    }
                }
            } else if (list.size() > 2 * width) prune();
        }
        seg.z[0] = seg.z[1] = 0;
        for (const State& q : list) if (q.key >> 1 == seg.end >> 1) seg.z[q.key & 1] += q.mass;
        seg.ok = seg.z[0] + seg.z[1] > 0;
    }
    Key next_want = 0;
    std::array<double, 8 * sizeof(Key)> next_factor{};

    bool attempt(const uint8_t* fired, const Settings& c, bool wide, double* z) {
        if (!prepare(fired, wide ? c.gate2 : c.gate)) return false;
        const size_t width = wide ? c.width2 : c.width;
        const double eps = wide ? c.eps2 : c.eps;
        double product = 1;                               // mean parity sign of the closed segments
        Segment seg;
        seg.from = 0; seg.key = seg.want = 0; seg.factor.fill(1.0);
        while (seg.from < int(steps.size())) {
            run(seg, width, eps, c.cut);
            if (!seg.ok) {
                if (wide) return false;
                run(seg, c.width2, c.eps2, c.cut);        // from the last cut on, looking for a new end
                if (!seg.ok) return false;
            } else if (!wide && seg.full && std::fabs(std::log((seg.z[0] + 1e-300) / (seg.z[1] + 1e-300))) < c.margin) {
                const Segment first = seg;
                const Key want = next_want;
                const std::array<double, 8 * sizeof(Key)> factor = next_factor;
                run(seg, c.width2, c.eps2, 0);
                if (!seg.ok) seg = first;
                next_want = want; next_factor = factor;
            }
            product *= (seg.z[0] - seg.z[1]) / (seg.z[0] + seg.z[1]);
            seg.from = seg.to; seg.key = seg.end; seg.want = next_want; seg.factor = next_factor;
        }
        z[0] = (1 + product) / 2; z[1] = (1 - product) / 2;
        return true;
    }

    int decode(const uint8_t* fired, const Settings& c, double* z) {
        propagate(fired, c.sweeps, c.scale, c.damping);
        if (attempt(fired, c, false, z)) return 0;
        if (attempt(fired, c, true, z)) return 1;
        int parity = 0;
        for (int i = 0; i < g.m; i++) if (posterior[i] < 0) parity ^= g.mech[i].obs;
        z[parity] = 1; z[1 - parity] = 0;
        return 2;
    }
};

const char* bad(const Settings& c) {
    if (c.sweeps < 1 || c.width < 1 || c.width > 2000 || c.width2 < 1 || c.width2 > 2000) return "sweeps at least 1, widths from 1 to 2000";
    if (!(c.cut > 0)) return "the cut must be above 0";
    return nullptr;
}

}  // namespace
}  // namespace qecref

using namespace qecref;

EXPORT void* qecref_fast_model(int detectors, int mechanisms, const uint8_t* logical, const double* p, const int32_t* begin, const int32_t* at, char* error, int size) {
    try { FloatState state(false); return new Model(detectors, mechanisms, logical, p, begin, at); }
    catch (const std::exception& e) { report(error, size, e.what()); return nullptr; }
}
EXPORT void qecref_free_fast_model(void* model) { delete static_cast<Model*>(model); }

// fired: shots x detectors, one byte each. settings: the eleven numbers of Settings in their order.
// out, three numbers per shot: estimated mass of class 0 and 1 (sum 1), status (0 normal, 1 whole shot repeated, 2 only a guess).
EXPORT int qecref_decode(const void* model, const uint8_t* fired, int shots, const double* settings, double* out, char* error, int size) {
    try {
        FloatState state(false);
        const Model& g = *static_cast<const Model*>(model);
        const double* s = settings;
        const Settings c{int(s[0]), float(s[1]), float(s[2]), float(s[3]), size_t(s[4]), s[5], s[6], s[7], size_t(s[8]), s[9], float(s[10])};
        if (const char* text = bad(c)) throw Error(text);
        Decoder<U> small(g);
        Decoder<Wide> large(g);
        for (int i = 0; i < shots; i++, out += 3) {
            const uint8_t* f = fired + size_t(i) * size_t(g.n);
            small.narrow = false;
            int status = small.decode(f, c, out);
            if (small.narrow) status = large.decode(f, c, out);
            out[2] = status;
        }
        return 0;
    } catch (const std::exception& e) { report(error, size, e.what()); return 1; }
}
