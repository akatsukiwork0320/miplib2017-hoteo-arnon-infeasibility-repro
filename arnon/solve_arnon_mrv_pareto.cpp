// solve_arnon_mrv_pareto.cpp
// Exact Exhaustive Decision Engine for B_3^m-EPG of K_{m,n} on {1..G}^2
// integrating:
//  1. Paper.12 Generalized Quotient/Pareto Dominance Reduction at EVERY node:
//     Bucket T by exact projection key K_P(b) = (b & unionP) in O(|T| log |T|);
//     within each identical-K_P bucket, eliminate any b2 that is a superset of b1 (b1 subseteq b2).
//     Symmetrically bucket P by K_T(a) = (a & unionT) and eliminate supersets!
//  2. Paper.14 Active-Line Deficiency Bound:
//     |Lambda_forced| + sum_{chosen v} (4 - line_count(v)) <= 4*(m + n) - m*n.
//  3. Pigeonhole Edge-Cover MRV Pivot Branching + Mutual Arc-Consistency + V_4 (x Z_2) Root Orbits.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <unordered_map>
#include <vector>

struct Mask256 {
    uint64_t w[4];
    bool operator==(const Mask256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool operator<(const Mask256& o) const {
        for (int i = 0; i < 4; ++i) {
            if (w[i] != o.w[i]) return w[i] < o.w[i];
        }
        return false;
    }
    bool empty() const {
        return (w[0] | w[1] | w[2] | w[3]) == 0ULL;
    }
    void set_bit(int b) {
        w[b >> 6] |= (1ULL << (b & 63));
    }
    bool test_bit(int b) const {
        return ((w[b >> 6] >> (b & 63)) & 1ULL) != 0ULL;
    }
};

struct Mask256Hasher {
    size_t operator()(const Mask256& m) const noexcept {
        uint64_t h = m.w[0] ^ (m.w[1] * 0x9e3779b97f4a7c15ULL) ^
                     (m.w[2] * 0xbf58476d1ce4e5b9ULL) ^ (m.w[3] * 0x94d049bb133111ebULL);
        h ^= (h >> 30);
        h *= 0xbf58476d1ce4e5b9ULL;
        return static_cast<size_t>(h ^ (h >> 27));
    }
};

static inline bool intersects(const Mask256& a, const Mask256& b) {
    return ((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) |
            (a.w[2] & b.w[2]) | (a.w[3] & b.w[3])) != 0ULL;
}

static inline bool is_subset(const Mask256& a, const Mask256& b) {
    return ((a.w[0] & ~b.w[0]) | (a.w[1] & ~b.w[1]) |
            (a.w[2] & ~b.w[2]) | (a.w[3] & ~b.w[3])) == 0ULL;
}

static inline Mask256 bit_or(const Mask256& a, const Mask256& b) {
    return Mask256{{a.w[0] | b.w[0], a.w[1] | b.w[1], a.w[2] | b.w[2], a.w[3] | b.w[3]}};
}

static inline Mask256 bit_and(const Mask256& a, const Mask256& b) {
    return Mask256{{a.w[0] & b.w[0], a.w[1] & b.w[1], a.w[2] & b.w[2], a.w[3] & b.w[3]}};
}

static inline Mask256 bit_andnot(const Mask256& a, const Mask256& b) {
    return Mask256{{a.w[0] & ~b.w[0], a.w[1] & ~b.w[1], a.w[2] & ~b.w[2], a.w[3] & ~b.w[3]}};
}

static inline int popcount256(const Mask256& a) {
    return __builtin_popcountll(a.w[0]) + __builtin_popcountll(a.w[1]) +
           __builtin_popcountll(a.w[2]) + __builtin_popcountll(a.w[3]);
}

struct PathWitness {
    int ori;
    int x0, x1, x3, x5;
    int y0, y2, y4;
};

struct Universe {
    int G;
    int total_edges;
    std::vector<Mask256> masks;
    std::vector<int> pop;
    std::vector<uint32_t> line_mask; // bits 0..G-1: rows 1..G; bits G..2G-1: cols 1..G
    std::vector<int> line_def;       // 4 - popcount(line_mask)
    std::vector<PathWitness> witnesses;
    std::vector<std::array<int, 4>> v4_img;
    std::vector<Mask256> line_unit_mask; // for each line l in 0..2G-1, Mask256 of its G-1 unit edges
};

Mask256 transform_mask_v4(const Mask256& m, int G, int sym) {
    if (sym == 0) return m;
    const int n_hedges = G * (G - 1);
    auto h_bit = [&](int y, int x) { return (y - 1) * (G - 1) + (x - 1); };
    auto v_bit = [&](int x, int y) { return n_hedges + (x - 1) * (G - 1) + (y - 1); };

    Mask256 out{{0, 0, 0, 0}};
    for (int y = 1; y <= G; ++y) {
        for (int x = 1; x <= G - 1; ++x) {
            if (m.test_bit(h_bit(y, x))) {
                if (sym == 1) out.set_bit(v_bit(y, x));
                else if (sym == 2) out.set_bit(h_bit(G + 1 - y, G - x));
                else out.set_bit(v_bit(G + 1 - y, G - x));
            }
        }
    }
    for (int x = 1; x <= G; ++x) {
        for (int y = 1; y <= G - 1; ++y) {
            if (m.test_bit(v_bit(x, y))) {
                if (sym == 1) out.set_bit(h_bit(x, y));
                else if (sym == 2) out.set_bit(v_bit(G + 1 - x, G - y));
                else out.set_bit(h_bit(G + 1 - x, G - y));
            }
        }
    }
    return out;
}

Universe build_universe(int G, int min_len) {
    Universe U;
    U.G = G;
    const int n_hedges = G * (G - 1);
    U.total_edges = 2 * n_hedges;
    auto h_bit = [&](int y, int x) { return (y - 1) * (G - 1) + (x - 1); };
    auto v_bit = [&](int x, int y) { return n_hedges + (x - 1) * (G - 1) + (y - 1); };

    U.line_unit_mask.assign(2 * G, Mask256{{0, 0, 0, 0}});
    for (int y = 1; y <= G; ++y) {
        for (int x = 1; x <= G - 1; ++x) U.line_unit_mask[y - 1].set_bit(h_bit(y, x));
    }
    for (int x = 1; x <= G; ++x) {
        for (int y = 1; y <= G - 1; ++y) U.line_unit_mask[G + x - 1].set_bit(v_bit(x, y));
    }

    std::unordered_map<Mask256, PathWitness, Mask256Hasher> table;
    table.reserve(100000);

    for (int x0 = 1; x0 <= G; ++x0)
        for (int x1 = x0; x1 <= G; ++x1)
            for (int x3 = x1; x3 <= G; ++x3)
                for (int y0 = 1; y0 <= G; ++y0)
                    for (int y2 = y0; y2 <= G; ++y2)
                        for (int y4 = y2; y4 <= G; ++y4) {
                            Mask256 m{{0, 0, 0, 0}};
                            for (int x = x0; x < x1; ++x) m.set_bit(h_bit(y0, x));
                            for (int y = y0; y < y2; ++y) m.set_bit(v_bit(x1, y));
                            for (int x = x1; x < x3; ++x) m.set_bit(h_bit(y2, x));
                            for (int y = y2; y < y4; ++y) m.set_bit(v_bit(x3, y));
                            if (popcount256(m) >= min_len) {
                                table.emplace(m, PathWitness{1, x0, x1, x3, x3, y0, y2, y4});
                            }
                        }

    for (int x1 = 1; x1 <= G; ++x1)
        for (int x3 = x1; x3 <= G; ++x3)
            for (int x5 = x3; x5 <= G; ++x5)
                for (int y0 = 1; y0 <= G; ++y0)
                    for (int y2 = y0; y2 <= G; ++y2)
                        for (int y4 = y2; y4 <= G; ++y4) {
                            Mask256 m{{0, 0, 0, 0}};
                            for (int y = y0; y < y2; ++y) m.set_bit(v_bit(x1, y));
                            for (int x = x1; x < x3; ++x) m.set_bit(h_bit(y2, x));
                            for (int y = y2; y < y4; ++y) m.set_bit(v_bit(x3, y));
                            for (int x = x3; x < x5; ++x) m.set_bit(h_bit(y4, x));
                            if (popcount256(m) >= min_len) {
                                table.emplace(m, PathWitness{0, x1, x1, x3, x5, y0, y2, y4});
                            }
                        }

    struct Item { Mask256 m; PathWitness w; int p; };
    std::vector<Item> items;
    items.reserve(table.size());
    for (const auto& kv : table) items.push_back({kv.first, kv.second, popcount256(kv.first)});
    std::sort(items.begin(), items.end(), [](const Item& a, const Item& b) {
        if (a.p != b.p) return a.p < b.p;
        return a.m < b.m;
    });

    std::unordered_map<Mask256, int, Mask256Hasher> idx_of;
    idx_of.reserve(items.size() * 2);
    for (int i = 0; i < static_cast<int>(items.size()); ++i) {
        U.masks.push_back(items[i].m);
        U.pop.push_back(items[i].p);
        U.witnesses.push_back(items[i].w);
        idx_of[items[i].m] = i;

        uint32_t lm = 0;
        for (int l = 0; l < 2 * G; ++l) {
            if (intersects(items[i].m, U.line_unit_mask[l])) lm |= (1U << l);
        }
        U.line_mask.push_back(lm);
        U.line_def.push_back(4 - __builtin_popcount(lm));
    }

    U.v4_img.resize(items.size());
    for (int i = 0; i < static_cast<int>(items.size()); ++i) {
        for (int s = 0; s < 4; ++s) {
            Mask256 tm = transform_mask_v4(U.masks[i], G, s);
            U.v4_img[i][s] = idx_of.at(tm);
        }
    }
    return U;
}

static inline uint32_t shared_lines_mask(const Universe& U, const Mask256& a, const Mask256& b) {
    Mask256 ov = bit_and(a, b);
    uint32_t lm = 0;
    for (int l = 0; l < 2 * U.G; ++l) {
        if (intersects(ov, U.line_unit_mask[l])) lm |= (1U << l);
    }
    return lm;
}

// Bucketed O(|vec| log |vec|) Generalized Pareto Dominance Filter!
// Eliminates idx2 if exists idx1 in vec with:
//   (mask[idx1] & proj_union) == (mask[idx2] & proj_union)  AND  mask[idx1] subseteq mask[idx2].
struct KeyEntry {
    Mask256 key;
    int pop;
    int idx;
};

static void pareto_filter_projected(const Universe& U, std::vector<int>& vec,
                                    const Mask256& proj_union, std::vector<KeyEntry>& scratch) {
    if (vec.size() <= 1) return;
    scratch.resize(vec.size());
    for (size_t i = 0; i < vec.size(); ++i) {
        int id = vec[i];
        scratch[i] = {bit_and(U.masks[id], proj_union), U.pop[id], id};
    }
    std::sort(scratch.begin(), scratch.end(), [](const KeyEntry& a, const KeyEntry& b) {
        if (!(a.key == b.key)) return a.key < b.key;
        if (a.pop != b.pop) return a.pop < b.pop;
        return a.idx < b.idx;
    });

    vec.clear();
    size_t i = 0;
    while (i < scratch.size()) {
        size_t j = i + 1;
        while (j < scratch.size() && scratch[j].key == scratch[i].key) ++j;
        // Process identical-key bucket [i, j)
        const size_t bucket_start = vec.size();
        for (size_t k = i; k < j; ++k) {
            int cand = scratch[k].idx;
            const int cpop = scratch[k].pop;
            const auto& cm = U.masks[cand];
            bool dom = false;
            const size_t cap = std::min(vec.size(), bucket_start + 128);
            for (size_t q = bucket_start; q < cap; ++q) {
                int kept = vec[q];
                if (U.pop[kept] < cpop && is_subset(U.masks[kept], cm)) {
                    dom = true;
                    break;
                }
            }
            if (!dom) vec.push_back(cand);
        }
        i = j;
    }
}

int solve_mrv_pareto(int m, int n, int G, int threads, double timeout_s) {
    auto t0 = std::chrono::steady_clock::now();
    const int min_len = std::min(m, n);
    const int max_def_budget = 4 * (m + n) - m * n;
    Universe U = build_universe(G, min_len);
    const int N = static_cast<int>(U.masks.size());

    std::vector<uint8_t> aliveA(N, 0), aliveB(N, 0);
    for (int i = 0; i < N; ++i) {
        if (U.pop[i] >= n) aliveA[i] = 1;
        if (U.pop[i] >= m) aliveB[i] = 1;
    }

    std::vector<int> orbit_id(N, -1);
    std::vector<int> orbit_rep;
    for (int i = 0; i < N; ++i) {
        if (!aliveA[i] || orbit_id[i] != -1) continue;
        int oid = static_cast<int>(orbit_rep.size());
        orbit_rep.push_back(i);
        for (int s = 0; s < 4; ++s) {
            int img = U.v4_img[i][s];
            if (aliveA[img] && orbit_id[img] == -1) orbit_id[img] = oid;
        }
    }
    const int num_orbits = static_cast<int>(orbit_rep.size());

    std::atomic<bool> found_sat{false};
    std::atomic<bool> timed_out{false};
    std::atomic<int> next_orb{0};
    std::atomic<uint64_t> total_nodes{0};
    std::mutex sol_mtx;
    std::vector<int> win_A, win_B;

    auto worker = [&]() {
        uint64_t local_nodes = 0;
        std::vector<KeyEntry> scratch;
        scratch.reserve(4096);

        while (!found_sat.load(std::memory_order_relaxed) && !timed_out.load(std::memory_order_relaxed)) {
            int oid = next_orb.fetch_add(1, std::memory_order_relaxed);
            if (oid >= num_orbits) break;

            double el0 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (el0 >= timeout_s) {
                timed_out.store(true, std::memory_order_relaxed);
                break;
            }

            int a0 = orbit_rep[oid];
            std::vector<int> A_chosen = {a0};
            std::vector<int> B_chosen;
            A_chosen.reserve(m);
            B_chosen.reserve(n);

            Mask256 usedA = U.masks[a0];
            Mask256 usedB{{0, 0, 0, 0}};

            std::vector<int> P0, T0;
            P0.reserve(N);
            T0.reserve(N);
            for (int i = 0; i < N; ++i) {
                if (aliveA[i] && orbit_id[i] >= oid && !(orbit_id[i] == oid && i <= a0)) {
                    if (!intersects(usedA, U.masks[i])) P0.push_back(i);
                }
                if (aliveB[i]) {
                    if (m == n && orbit_id[i] < oid) continue;
                    if (intersects(usedA, U.masks[i])) T0.push_back(i);
                }
            }

            auto dfs = [&](auto& self, std::vector<int> P, std::vector<int> T,
                           Mask256 uA_used, Mask256 uB_used,
                           int sum_def_chosen, uint32_t forced_lines) -> bool {
                if ((++local_nodes & 1023ULL) == 0ULL) {
                    if (found_sat.load(std::memory_order_relaxed)) return false;
                    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    if (el >= timeout_s) {
                        timed_out.store(true, std::memory_order_relaxed);
                        return false;
                    }
                }

                const int kA = static_cast<int>(A_chosen.size());
                const int kB = static_cast<int>(B_chosen.size());
                const int remA = m - kA;
                const int remB = n - kB;

                if (remA == 0 && remB == 0) {
                    std::lock_guard<std::mutex> lk(sol_mtx);
                    if (!found_sat.load()) {
                        found_sat.store(true);
                        win_A = A_chosen;
                        win_B = B_chosen;
                    }
                    return true;
                }

                // Active-Line Deficiency Check (minimum active lines is max(4, popcount(forced_lines)) for m,n>=3)
                int min_lines = __builtin_popcount(forced_lines);
                if (m >= 4 && n >= 4 && min_lines < 4) min_lines = 4;
                if (min_lines + sum_def_chosen > max_def_budget) return false;

                Mask256 unionP{{0, 0, 0, 0}}, unionT{{0, 0, 0, 0}};
                int iter = 0;
                while (true) {
                    if (static_cast<int>(P.size()) < remA || static_cast<int>(T.size()) < remB) return false;

                    unionT = Mask256{{0, 0, 0, 0}};
                    for (int idx : T) unionT = bit_or(unionT, U.masks[idx]);

                    if (remB > 0) {
                        for (int a_idx : A_chosen) {
                            if (popcount256(bit_and(bit_andnot(U.masks[a_idx], uB_used), unionT)) < remB)
                                return false;
                        }
                    }

                    bool changed = false;
                    unionP = Mask256{{0, 0, 0, 0}};
                    if (remA > 0) {
                        const int max_allow_def = max_def_budget - min_lines - sum_def_chosen;
                        size_t wp = 0;
                        for (int a_idx : P) {
                            if (U.line_def[a_idx] > max_allow_def) continue;
                            if (remB == 0 || popcount256(bit_and(bit_andnot(U.masks[a_idx], uB_used), unionT)) >= remB) {
                                unionP = bit_or(unionP, U.masks[a_idx]);
                                P[wp++] = a_idx;
                            }
                        }
                        if (wp != P.size()) {
                            changed = true;
                            P.resize(wp);
                        }
                        if (static_cast<int>(P.size()) < remA) return false;
                    }

                    if (remA > 0 && remB > 0) {
                        if (popcount256(bit_and(unionP, unionT)) < remA * remB) return false;
                    }

                    if (remA > 0) {
                        for (int b_idx : B_chosen) {
                            if (popcount256(bit_and(bit_andnot(U.masks[b_idx], uA_used), unionP)) < remA)
                                return false;
                        }
                    }

                    if (remB > 0) {
                        const int max_allow_def = max_def_budget - min_lines - sum_def_chosen;
                        size_t wt = 0;
                        for (int b_idx : T) {
                            if (U.line_def[b_idx] > max_allow_def) continue;
                            if (remA == 0 || popcount256(bit_and(bit_andnot(U.masks[b_idx], uA_used), unionP)) >= remA) {
                                T[wt++] = b_idx;
                            }
                        }
                        if (wt != T.size()) {
                            changed = true;
                            T.resize(wt);
                        }
                        if (static_cast<int>(T.size()) < remB) return false;
                    }

                    // Run Generalized Paper.12 Pareto Dominance Reduction once at fixpoint!
                    if (!changed) {
                        if (iter == 0) {
                            size_t oldT = T.size(), oldP = P.size();
                            if (remB > 0 && T.size() <= 4000) {
                                pareto_filter_projected(U, T, unionP, scratch);
                                if (static_cast<int>(T.size()) < remB) return false;
                            }
                            if (remA > 0 && P.size() <= 4000) {
                                // Recompute unionT if T shrank!
                                if (T.size() != oldT) {
                                    unionT = Mask256{{0, 0, 0, 0}};
                                    for (int idx : T) unionT = bit_or(unionT, U.masks[idx]);
                                }
                                pareto_filter_projected(U, P, unionT, scratch);
                                if (static_cast<int>(P.size()) < remA) return false;
                            }
                            if (T.size() != oldT || P.size() != oldP) {
                                ++iter;
                                continue; // Re-propagate tighter unionT / unionP!
                            }
                        }
                        break;
                    }
                }

                // If one side is completely chosen (remA == 0 or remB == 0), `T` (or `P`) has been Pareto-reduced
                // to a pure disjoint-set problem (`key == 0` bucket!). Solve directly with disjoint packing check!
                if (remA == 0) {
                    // Check total unionT popcount >= sum of smallest remB popcounts in T
                    int need = 0;
                    std::vector<int> pops;
                    pops.reserve(T.size());
                    for (int b_idx : T) pops.push_back(U.pop[b_idx]);
                    std::nth_element(pops.begin(), pops.begin() + remB, pops.end());
                    for (int i = 0; i < remB; ++i) need += pops[i];
                    if (popcount256(unionT) < need) return false;
                }
                if (remB == 0) {
                    int need = 0;
                    std::vector<int> pops;
                    pops.reserve(P.size());
                    for (int a_idx : P) pops.push_back(U.pop[a_idx]);
                    std::nth_element(pops.begin(), pops.begin() + remA, pops.end());
                    for (int i = 0; i < remA; ++i) need += pops[i];
                    if (popcount256(unionP) < need) return false;
                }

                // Pigeonhole Edge-Cover MRV Pivot Selection
                bool branch_on_T = true;
                std::vector<int> best_cands;
                int best_cands_sz = 1000000000;

                if (remB > 0) {
                    for (int a_idx : A_chosen) {
                        Mask256 avail = bit_and(bit_andnot(U.masks[a_idx], uB_used), unionT);
                        int L = popcount256(avail);
                        if (L < remB) return false;
                        int subset_sz = L - remB + 1;

                        std::pair<int, int> edegs[64];
                        int ne = 0;
                        for (int w = 0; w < 4; ++w) {
                            uint64_t x = avail.w[w];
                            while (x) {
                                int bit = (w << 6) + __builtin_ctzll(x);
                                int deg = 0;
                                const uint64_t mask1 = (1ULL << (bit & 63));
                                const int word_i = (bit >> 6);
                                for (int b_idx : T) {
                                    if (U.masks[b_idx].w[word_i] & mask1) ++deg;
                                }
                                edegs[ne++] = {deg, bit};
                                x &= (x - 1);
                            }
                        }
                        std::sort(edegs, edegs + ne);
                        Mask256 S_mask{{0, 0, 0, 0}};
                        for (int i = 0; i < subset_sz; ++i) S_mask.set_bit(edegs[i].second);

                        std::vector<int> cset;
                        for (int b_idx : T) {
                            if (intersects(U.masks[b_idx], S_mask)) cset.push_back(b_idx);
                        }
                        if (cset.empty()) return false;
                        if (static_cast<int>(cset.size()) < best_cands_sz) {
                            best_cands_sz = static_cast<int>(cset.size());
                            best_cands = std::move(cset);
                            branch_on_T = true;
                            if (best_cands_sz <= 1) break;
                        }
                    }
                }

                if (remA > 0 && best_cands_sz > 1) {
                    for (int b_idx : B_chosen) {
                        Mask256 avail = bit_and(bit_andnot(U.masks[b_idx], uA_used), unionP);
                        int L = popcount256(avail);
                        if (L < remA) return false;
                        int subset_sz = L - remA + 1;

                        std::pair<int, int> edegs[64];
                        int ne = 0;
                        for (int w = 0; w < 4; ++w) {
                            uint64_t x = avail.w[w];
                            while (x) {
                                int bit = (w << 6) + __builtin_ctzll(x);
                                int deg = 0;
                                const uint64_t mask1 = (1ULL << (bit & 63));
                                const int word_i = (bit >> 6);
                                for (int a_idx : P) {
                                    if (U.masks[a_idx].w[word_i] & mask1) ++deg;
                                }
                                edegs[ne++] = {deg, bit};
                                x &= (x - 1);
                            }
                        }
                        std::sort(edegs, edegs + ne);
                        Mask256 S_mask{{0, 0, 0, 0}};
                        for (int i = 0; i < subset_sz; ++i) S_mask.set_bit(edegs[i].second);

                        std::vector<int> cset;
                        for (int a_idx : P) {
                            if (intersects(U.masks[a_idx], S_mask)) cset.push_back(a_idx);
                        }
                        if (cset.empty()) return false;
                        if (static_cast<int>(cset.size()) < best_cands_sz) {
                            best_cands_sz = static_cast<int>(cset.size());
                            best_cands = std::move(cset);
                            branch_on_T = false;
                            if (best_cands_sz <= 1) break;
                        }
                    }
                }

                if (branch_on_T) {
                    std::vector<int> curT = std::move(T);
                    for (int c_pick : best_cands) {
                        auto it = std::find(curT.begin(), curT.end(), c_pick);
                        if (it != curT.end()) curT.erase(it);

                        const auto& bm = U.masks[c_pick];
                        int ndef = sum_def_chosen + U.line_def[c_pick];
                        uint32_t nforced = forced_lines;
                        for (int a_idx : A_chosen) {
                            uint32_t sl = shared_lines_mask(U, U.masks[a_idx], bm);
                            if (__builtin_popcount(sl) == 1) nforced |= sl;
                        }
                        if (std::max(4, __builtin_popcount(nforced)) + ndef > max_def_budget && m >= 4 && n >= 4) {
                            if (static_cast<int>(curT.size()) < remB) break;
                            continue;
                        }

                        std::vector<int> nT;
                        nT.reserve(curT.size());
                        for (int b_idx : curT) {
                            if (!intersects(bm, U.masks[b_idx])) nT.push_back(b_idx);
                        }
                        if (static_cast<int>(nT.size()) < remB - 1) {
                            if (static_cast<int>(curT.size()) < remB) break;
                            continue;
                        }
                        std::vector<int> nP;
                        nP.reserve(P.size());
                        for (int a_idx : P) {
                            if (intersects(bm, U.masks[a_idx])) nP.push_back(a_idx);
                        }
                        if (static_cast<int>(nP.size()) < remA) {
                            if (static_cast<int>(curT.size()) < remB) break;
                            continue;
                        }

                        B_chosen.push_back(c_pick);
                        if (self(self, std::move(nP), std::move(nT), uA_used, bit_or(uB_used, bm), ndef, nforced))
                            return true;
                        B_chosen.pop_back();

                        if (found_sat.load(std::memory_order_relaxed) || timed_out.load(std::memory_order_relaxed))
                            return false;
                        if (static_cast<int>(curT.size()) < remB) break;
                    }
                } else {
                    std::vector<int> curP = std::move(P);
                    for (int c_pick : best_cands) {
                        auto it = std::find(curP.begin(), curP.end(), c_pick);
                        if (it != curP.end()) curP.erase(it);

                        const auto& am = U.masks[c_pick];
                        int ndef = sum_def_chosen + U.line_def[c_pick];
                        uint32_t nforced = forced_lines;
                        for (int b_idx : B_chosen) {
                            uint32_t sl = shared_lines_mask(U, am, U.masks[b_idx]);
                            if (__builtin_popcount(sl) == 1) nforced |= sl;
                        }
                        if (std::max(4, __builtin_popcount(nforced)) + ndef > max_def_budget && m >= 4 && n >= 4) {
                            if (static_cast<int>(curP.size()) < remA) break;
                            continue;
                        }

                        std::vector<int> nP;
                        nP.reserve(curP.size());
                        for (int a_idx : curP) {
                            if (!intersects(am, U.masks[a_idx])) nP.push_back(a_idx);
                        }
                        if (static_cast<int>(nP.size()) < remA - 1) {
                            if (static_cast<int>(curP.size()) < remA) break;
                            continue;
                        }
                        std::vector<int> nT;
                        nT.reserve(T.size());
                        for (int b_idx : T) {
                            if (intersects(am, U.masks[b_idx])) nT.push_back(b_idx);
                        }
                        if (static_cast<int>(nT.size()) < remB) {
                            if (static_cast<int>(curP.size()) < remA) break;
                            continue;
                        }

                        A_chosen.push_back(c_pick);
                        if (self(self, std::move(nP), std::move(nT), bit_or(uA_used, am), uB_used, ndef, nforced))
                            return true;
                        A_chosen.pop_back();

                        if (found_sat.load(std::memory_order_relaxed) || timed_out.load(std::memory_order_relaxed))
                            return false;
                        if (static_cast<int>(curP.size()) < remA) break;
                    }
                }
                return false;
            };

            dfs(dfs, std::move(P0), std::move(T0), usedA, usedB, U.line_def[a0], 0U);
        }
        total_nodes.fetch_add(local_nodes, std::memory_order_relaxed);
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("Pareto-MRV K_{%d,%d} on {1..%d}^2 (|U|=%d, orbits=%d): %s in %.4fs (nodes=%llu)\n",
                m, n, G, N, num_orbits,
                timed_out.load() ? "TIMEOUT" : (found_sat.load() ? "SAT" : "UNSAT"),
                el, static_cast<unsigned long long>(total_nodes.load()));
    if (found_sat.load()) {
        for (int i = 0; i < m; ++i) {
            const auto& w = U.witnesses[win_A[i]];
            std::printf("  A[%d]: ori=%d x=(%d,%d,%d,%d) y=(%d,%d,%d)\n", i, w.ori, w.x0, w.x1, w.x3, w.x5, w.y0, w.y2, w.y4);
        }
        for (int j = 0; j < n; ++j) {
            const auto& w = U.witnesses[win_B[j]];
            std::printf("  B[%d]: ori=%d x=(%d,%d,%d,%d) y=(%d,%d,%d)\n", j, w.ori, w.x0, w.x1, w.x3, w.x5, w.y0, w.y2, w.y4);
        }
    }
    std::fflush(stdout);
    if (timed_out.load()) return -1;
    return found_sat.load() ? 1 : 0;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::strcmp(argv[1], "--quick-verify") == 0) {
        if (solve_mrv_pareto(4, 6, 6, 20, 15.0) != 1) return 1;
        if (solve_mrv_pareto(5, 5, 8, 20, 15.0) != 1) return 1;
        for (int g = 4; g <= 6; ++g) {
            if (solve_mrv_pareto(6, 6, g, 20, 15.0) != 0) return 1;
        }
        std::printf("DIRECT2D_QUICK_VERIFY_OK\n");
        return 0;
    }
    solve_mrv_pareto(4, 6, 6, 20, 10.0);
    solve_mrv_pareto(5, 5, 8, 20, 10.0);
    solve_mrv_pareto(5, 6, 11, 20, 10.0);
    for (int g = 4; g <= 11; ++g) {
        solve_mrv_pareto(6, 6, g, 20, 15.0);
    }
    return 0;
}
