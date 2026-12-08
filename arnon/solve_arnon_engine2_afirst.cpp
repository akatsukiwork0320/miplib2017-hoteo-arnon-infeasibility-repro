// solve_arnon_engine2_afirst.cpp
// Distinct Second Implementation (Engine 2) on the 25-Topology Reduction for B_3^m-EPG of K_{m,n}.
//
// Architectural Independence from Engine 1 (solve_arnon_skeleton_1d.cpp):
//  - Data Representation: Explicit 1D integer interval pairs [lo, hi] per line (no Mask320 bit-packing).
//  - Skeleton Construction: Dynamic equivalence-class grouping of raw 7-tuple monotone staircases
//    (ori, x0, x1, x3, x5, y0, y2, y4) by their fixed bend-anchor signatures.
//  - Root Symmetry: V_4 / Z_2 geometric orbit canonicalization (does NOT use Rarest-Line A<->B Partition).
//  - Search Algorithm: Pure Part-A-First Depth-m Recursion (choosing A[0] < A[1] < ... < A[m-1] while
//    maintaining the incrementally filtered transversal candidate list T_k for Part B), followed by
//    Bron-Kerbosch with greedy-coloring upper bound for n-cliques on T_m and backtracking 1D interval
//    assignment across lines!

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <mutex>
#include <thread>
#include <utility>
#include <vector>

struct Interval1D {
    int lo, hi; // covers unit segments [lo, lo+1], ..., [hi-1, hi] (non-empty iff lo < hi)
    bool overlaps(const Interval1D& o) const {
        return std::max(lo, o.lo) < std::min(hi, o.hi);
    }
    bool contains(const Interval1D& o) const {
        return lo <= o.lo && o.hi <= hi;
    }
    bool operator==(const Interval1D& o) const { return lo == o.lo && hi == o.hi; }
    bool operator<(const Interval1D& o) const { return (lo != o.lo) ? (lo < o.lo) : (hi < o.hi); }
};

struct SkelTemplate {
    int id;
    int def;
    uint32_t used_lines;
    // For each line l in 0..r+c-1:
    std::vector<Interval1D> core_iv;       // core_iv[l] has lo < hi iff mandatory core on line l is non-empty
    std::vector<Interval1D> max_iv;        // max_iv[l] has lo < hi iff skeleton touches line l
    std::vector<std::vector<Interval1D>> opts_iv; // all valid 1D intervals on line l
    int max_total_len;
};

static inline bool skel_cores_disjoint(int nlines, const SkelTemplate& a, const SkelTemplate& b) {
    uint32_t common = a.used_lines & b.used_lines;
    while (common) {
        int l = __builtin_ctz(common);
        common &= (common - 1);
        if (a.core_iv[l].lo < a.core_iv[l].hi && b.core_iv[l].lo < b.core_iv[l].hi) {
            if (a.core_iv[l].overlaps(b.core_iv[l])) return false;
        }
    }
    return true;
}

static inline bool skel_max_intersects(int nlines, const SkelTemplate& a, const SkelTemplate& b) {
    uint32_t common = a.used_lines & b.used_lines;
    while (common) {
        int l = __builtin_ctz(common);
        common &= (common - 1);
        if (a.max_iv[l].overlaps(b.max_iv[l])) return true;
    }
    return false;
}

static inline int skel_core_shared_lines(int nlines, const SkelTemplate& a, const SkelTemplate& b) {
    uint32_t common = a.used_lines & b.used_lines;
    int cnt = 0;
    while (common) {
        int l = __builtin_ctz(common);
        common &= (common - 1);
        if (a.core_iv[l].lo < a.core_iv[l].hi && b.core_iv[l].lo < b.core_iv[l].hi) {
            if (a.core_iv[l].overlaps(b.core_iv[l])) ++cnt;
        }
    }
    return cnt;
}

struct Engine2Model {
    int r, c, nlines, GX, GY;
    std::vector<SkelTemplate> skels;
    std::vector<std::vector<uint8_t>> core_compat; // S x S: 1 iff cores disjoint
    std::vector<std::vector<uint8_t>> max_adj;     // S x S: 1 iff max_ivs overlap
    std::vector<std::vector<int>> min_dup_cost;    // S x S: max(0, core_shared_lines - 1)
    std::vector<std::array<int, 4>> sym_map;
    int nsyms;
};

Engine2Model build_engine2_model(int r, int c, int min_len, int max_def) {
    Engine2Model M;
    M.r = r;
    M.c = c;
    M.nlines = r + c;
    M.GX = 3 * c;
    M.GY = 3 * r;

    auto y_pos = [](int ri) { return 3 * ri + 2; };
    auto x_pos = [](int ci) { return 3 * ci + 2; };
    std::vector<int> y_to_ri(M.GY + 1, -1), x_to_ci(M.GX + 1, -1);
    for (int ri = 0; ri < r; ++ri) y_to_ri[y_pos(ri)] = ri;
    for (int ci = 0; ci < c; ++ci) x_to_ci[x_pos(ci)] = ci;

    // Classify every valid raw 7-tuple (ori, x0..x5, y0..y4) dynamically by its canonical anchor signature!
    // Anchor signature: for each line l in 0..r+c-1, record:
    //   (0, 0) if unused;
    //   (1, fixed_lo * 100 + fixed_hi) if both endpoints lie on perpendicular active lines and are fixed;
    //   (2, fixed_hi) if right/top endpoint is anchored and left/bottom is free;
    //   (3, fixed_lo) if left/bottom endpoint is anchored and right/top is free;
    //   (4, 0) if 0-bend free segment on single line l.
    using Sig = std::vector<std::pair<int, int>>;
    std::map<Sig, std::vector<std::vector<Interval1D>>> groups;

    auto register_path = [&](const std::array<Interval1D, 20>& ivs, const std::array<int, 20>& kinds,
                             const std::array<int, 20>& anchors) {
        int used = 0, len = 0;
        for (int l = 0; l < M.nlines; ++l) {
            if (ivs[l].lo < ivs[l].hi) {
                ++used;
                len += (ivs[l].hi - ivs[l].lo);
            }
        }
        if (used == 0 || len < min_len || (4 - used) > max_def) return;
        Sig sig(M.nlines, {0, 0});
        for (int l = 0; l < M.nlines; ++l) {
            if (ivs[l].lo < ivs[l].hi) sig[l] = {kinds[l], anchors[l]};
        }
        auto& g = groups[sig];
        if (g.empty()) g.resize(M.nlines);
        for (int l = 0; l < M.nlines; ++l) {
            if (ivs[l].lo < ivs[l].hi) g[l].push_back(ivs[l]);
        }
    };

    // Enumerate ori = 1 (HVHV: x5 = x3) from raw coordinates directly!
    for (int x1 = 1; x1 <= M.GX; ++x1) {
        int ci1 = x_to_ci[x1];
        for (int x3 = x1; x3 <= M.GX; ++x3) {
            int ci3 = x_to_ci[x3];
            for (int y2 = 1; y2 <= M.GY; ++y2) {
                int ri2 = y_to_ri[y2];
                if (ri2 == -1) continue;
                for (int y0 = 1; y0 <= y2; ++y0) {
                    int ri0 = y_to_ri[y0];
                    if (y0 < y2 && ci1 == -1) continue;
                    int x0_lo = (ri0 != -1) ? 1 : x1;
                    int y4_hi = (ci3 != -1) ? M.GY : y2;
                    for (int x0 = x0_lo; x0 <= x1; ++x0) {
                        for (int y4 = y2; y4 <= y4_hi; ++y4) {
                            std::array<Interval1D, 20> ivs{};
                            std::array<int, 20> kinds{}, anch{};
                            bool h1 = (x0 < x1), v1 = (y0 < y2), h2 = (x1 < x3), v2 = (y2 < y4);
                            if (!h1 && !v1 && !h2 && !v2) continue;

                            // Merge collinear segments on same row (ri0 == ri2) or same col (ci1 == ci3)!
                            if (h1 && h2 && ri0 == ri2) {
                                // [x0, x3] on ri2: if v2 present, right anchored at x3; if no v1 and no v2, 0-bend!
                                ivs[ri2] = {x0, x3};
                                if (v2) { kinds[ri2] = 2; anch[ri2] = x3; }
                                else { kinds[ri2] = 4; anch[ri2] = 0; }
                            } else {
                                if (h1) {
                                    ivs[ri0] = {x0, x1};
                                    if (v1 || v2) { kinds[ri0] = 2; anch[ri0] = x1; }
                                    else { kinds[ri0] = 4; anch[ri0] = 0; }
                                }
                                if (h2) {
                                    ivs[ri2] = {x1, x3};
                                    if (v1 && v2) { kinds[ri2] = 1; anch[ri2] = x1 * 100 + x3; }
                                    else if (v1 && !v2) { kinds[ri2] = 3; anch[ri2] = x1; }
                                    else if (!v1 && v2) { kinds[ri2] = 2; anch[ri2] = x3; }
                                    else { kinds[ri2] = 4; anch[ri2] = 0; }
                                }
                            }

                            if (v1 && v2 && ci1 == ci3) {
                                ivs[r + ci1] = {y0, y4};
                                if (h1) { kinds[r + ci1] = 3; anch[r + ci1] = y0; }
                                else { kinds[r + ci1] = 4; anch[r + ci1] = 0; }
                            } else {
                                if (v1) {
                                    ivs[r + ci1] = {y0, y2};
                                    if (h1 && (h2 || v2)) { kinds[r + ci1] = 1; anch[r + ci1] = y0 * 100 + y2; }
                                    else if (h1) { kinds[r + ci1] = 3; anch[r + ci1] = y0; }
                                    else if (h2 || v2) { kinds[r + ci1] = 2; anch[r + ci1] = y2; }
                                    else { kinds[r + ci1] = 4; anch[r + ci1] = 0; }
                                }
                                if (v2) {
                                    ivs[r + ci3] = {y2, y4};
                                    if (h1 || v1 || h2) { kinds[r + ci3] = 3; anch[r + ci3] = y2; }
                                    else { kinds[r + ci3] = 4; anch[r + ci3] = 0; }
                                }
                            }
                            register_path(ivs, kinds, anch);
                        }
                    }
                }
            }
        }
    }

    // Pure 0-bend vertical/horizontal when max_def >= 3
    if (max_def >= 3) {
        for (int ci = 0; ci < c; ++ci)
            for (int y0 = 1; y0 <= M.GY; ++y0)
                for (int y4 = y0 + min_len; y4 <= M.GY; ++y4) {
                    std::array<Interval1D, 20> ivs{}; std::array<int, 20> kinds{}, anch{};
                    ivs[r + ci] = {y0, y4}; kinds[r + ci] = 4;
                    register_path(ivs, kinds, anch);
                }
        for (int ri = 0; ri < r; ++ri)
            for (int x0 = 1; x0 <= M.GX; ++x0)
                for (int x5 = x0 + min_len; x5 <= M.GX; ++x5) {
                    std::array<Interval1D, 20> ivs{}; std::array<int, 20> kinds{}, anch{};
                    ivs[ri] = {x0, x5}; kinds[ri] = 4;
                    register_path(ivs, kinds, anch);
                }
    }

    // Enumerate ori = 0 (VHVH: x0 = x1) from raw coordinates directly!
    for (int x1 = 1; x1 <= M.GX; ++x1) {
        int ci1 = x_to_ci[x1];
        for (int x3 = x1; x3 <= M.GX; ++x3) {
            int ci3 = x_to_ci[x3];
            for (int y2 = 1; y2 <= M.GY; ++y2) {
                int ri2 = y_to_ri[y2];
                if (ri2 == -1) continue;
                int y0_lo = (ci1 != -1) ? 1 : y2;
                for (int y4 = y2; y4 <= M.GY; ++y4) {
                    int ri4 = y_to_ri[y4];
                    if (y2 < y4 && ci3 == -1) continue;
                    int x5_hi = (ri4 != -1) ? M.GX : x3;
                    for (int y0 = y0_lo; y0 <= y2; ++y0) {
                        for (int x5 = x3; x5 <= x5_hi; ++x5) {
                            std::array<Interval1D, 20> ivs{};
                            std::array<int, 20> kinds{}, anch{};
                            bool v1 = (y0 < y2), h2 = (x1 < x3), v2 = (y2 < y4), h3 = (x3 < x5);
                            if (!v1 && !h2 && !v2 && !h3) continue;

                            if (v1 && v2 && ci1 == ci3) {
                                ivs[r + ci1] = {y0, y4};
                                if (h3) { kinds[r + ci1] = 2; anch[r + ci1] = y4; }
                                else { kinds[r + ci1] = 4; anch[r + ci1] = 0; }
                            } else {
                                if (v1) {
                                    ivs[r + ci1] = {y0, y2};
                                    if (h2 || v2 || h3) { kinds[r + ci1] = 2; anch[r + ci1] = y2; }
                                    else { kinds[r + ci1] = 4; anch[r + ci1] = 0; }
                                }
                                if (v2) {
                                    ivs[r + ci3] = {y2, y4};
                                    if ((v1 || h2) && h3) { kinds[r + ci3] = 1; anch[r + ci3] = y2 * 100 + y4; }
                                    else if (v1 || h2) { kinds[r + ci3] = 3; anch[r + ci3] = y2; }
                                    else if (h3) { kinds[r + ci3] = 2; anch[r + ci3] = y4; }
                                    else { kinds[r + ci3] = 4; anch[r + ci3] = 0; }
                                }
                            }

                            if (h2 && h3 && ri2 == ri4) {
                                ivs[ri2] = {x1, x5};
                                if (v1) { kinds[ri2] = 3; anch[ri2] = x1; }
                                else { kinds[ri2] = 4; anch[ri2] = 0; }
                            } else {
                                if (h2) {
                                    ivs[ri2] = {x1, x3};
                                    if (v1 && (v2 || h3)) { kinds[ri2] = 1; anch[ri2] = x1 * 100 + x3; }
                                    else if (v1) { kinds[ri2] = 3; anch[ri2] = x1; }
                                    else if (v2 || h3) { kinds[ri2] = 2; anch[ri2] = x3; }
                                    else { kinds[ri2] = 4; anch[ri2] = 0; }
                                }
                                if (h3) {
                                    ivs[ri4] = {x3, x5};
                                    if (v1 || h2 || v2) { kinds[ri4] = 3; anch[ri4] = x3; }
                                    else { kinds[ri4] = 4; anch[ri4] = 0; }
                                }
                            }
                            register_path(ivs, kinds, anch);
                        }
                    }
                }
            }
        }
    }

    for (auto& [sig, g] : groups) {
        SkelTemplate st{};
        st.id = static_cast<int>(M.skels.size());
        st.used_lines = 0;
        st.core_iv.assign(M.nlines, {0, 0});
        st.max_iv.assign(M.nlines, {0, 0});
        st.opts_iv.resize(M.nlines);
        st.max_total_len = 0;

        for (int l = 0; l < M.nlines; ++l) {
            auto& v = g[l];
            if (v.empty()) continue;
            std::sort(v.begin(), v.end());
            v.erase(std::unique(v.begin(), v.end()), v.end());
            st.used_lines |= (1U << l);
            st.opts_iv[l] = v;

            int inter_lo = v[0].lo, inter_hi = v[0].hi;
            int uni_lo = v[0].lo, uni_hi = v[0].hi;
            int max_l = 0;
            for (const auto& iv : v) {
                inter_lo = std::max(inter_lo, iv.lo);
                inter_hi = std::min(inter_hi, iv.hi);
                uni_lo = std::min(uni_lo, iv.lo);
                uni_hi = std::max(uni_hi, iv.hi);
                max_l = std::max(max_l, iv.hi - iv.lo);
            }
            if (inter_lo < inter_hi) st.core_iv[l] = {inter_lo, inter_hi};
            st.max_iv[l] = {uni_lo, uni_hi};
            st.max_total_len += max_l;
        }
        st.def = 4 - __builtin_popcount(st.used_lines);
        if (st.max_total_len >= min_len && st.def <= max_def) {
            M.skels.push_back(std::move(st));
        }
    }

    const int S = static_cast<int>(M.skels.size());
    M.core_compat.assign(S, std::vector<uint8_t>(S, 0));
    M.max_adj.assign(S, std::vector<uint8_t>(S, 0));
    M.min_dup_cost.assign(S, std::vector<int>(S, 0));

    for (int i = 0; i < S; ++i) {
        for (int j = 0; j < S; ++j) {
            M.core_compat[i][j] = skel_cores_disjoint(M.nlines, M.skels[i], M.skels[j]) ? 1 : 0;
            M.max_adj[i][j] = skel_max_intersects(M.nlines, M.skels[i], M.skels[j]) ? 1 : 0;
            M.min_dup_cost[i][j] = std::max(0, skel_core_shared_lines(M.nlines, M.skels[i], M.skels[j]) - 1);
        }
    }

    // V_4 / Z_2 geometric symmetry mapping on SkelTemplate via (core_iv, max_iv)
    M.nsyms = (r == c) ? 4 : 2;
    M.sym_map.resize(S);
    auto map_skel = [&](const SkelTemplate& st, int sym) -> int {
        if (sym == 0) return st.id;
        std::vector<Interval1D> tc(M.nlines, {0, 0}), tm(M.nlines, {0, 0});
        for (int ri = 0; ri < r; ++ri) {
            if (st.max_iv[ri].lo < st.max_iv[ri].hi) {
                if (sym == 1) {
                    tc[r - 1 - ri] = (st.core_iv[ri].lo < st.core_iv[ri].hi)
                        ? Interval1D{M.GX + 1 - st.core_iv[ri].hi, M.GX + 1 - st.core_iv[ri].lo} : Interval1D{0, 0};
                    tm[r - 1 - ri] = {M.GX + 1 - st.max_iv[ri].hi, M.GX + 1 - st.max_iv[ri].lo};
                } else if (sym == 2) {
                    tc[r + ri] = st.core_iv[ri];
                    tm[r + ri] = st.max_iv[ri];
                } else {
                    tc[r + (r - 1 - ri)] = (st.core_iv[ri].lo < st.core_iv[ri].hi)
                        ? Interval1D{M.GX + 1 - st.core_iv[ri].hi, M.GX + 1 - st.core_iv[ri].lo} : Interval1D{0, 0};
                    tm[r + (r - 1 - ri)] = {M.GX + 1 - st.max_iv[ri].hi, M.GX + 1 - st.max_iv[ri].lo};
                }
            }
        }
        for (int ci = 0; ci < c; ++ci) {
            if (st.max_iv[r + ci].lo < st.max_iv[r + ci].hi) {
                if (sym == 1) {
                    tc[r + (c - 1 - ci)] = (st.core_iv[r + ci].lo < st.core_iv[r + ci].hi)
                        ? Interval1D{M.GY + 1 - st.core_iv[r + ci].hi, M.GY + 1 - st.core_iv[r + ci].lo} : Interval1D{0, 0};
                    tm[r + (c - 1 - ci)] = {M.GY + 1 - st.max_iv[r + ci].hi, M.GY + 1 - st.max_iv[r + ci].lo};
                } else if (sym == 2) {
                    tc[ci] = st.core_iv[r + ci];
                    tm[ci] = st.max_iv[r + ci];
                } else {
                    tc[c - 1 - ci] = (st.core_iv[r + ci].lo < st.core_iv[r + ci].hi)
                        ? Interval1D{M.GY + 1 - st.core_iv[r + ci].hi, M.GY + 1 - st.core_iv[r + ci].lo} : Interval1D{0, 0};
                    tm[c - 1 - ci] = {M.GY + 1 - st.max_iv[r + ci].hi, M.GY + 1 - st.max_iv[r + ci].lo};
                }
            }
        }
        for (int j = 0; j < S; ++j) {
            if (M.skels[j].core_iv == tc && M.skels[j].max_iv == tm) return j;
        }
        std::fprintf(stderr, "FATAL Engine2: symmetry closure failed!\n");
        std::exit(2);
    };
    for (int i = 0; i < S; ++i) {
        for (int s = 0; s < M.nsyms; ++s) M.sym_map[i][s] = map_skel(M.skels[i], s);
    }
    return M;
}

// Exact 1D Interval Realizability Verifier using Interval1D structs directly!
static bool check_1d_intervals_engine2(const Engine2Model& M, int m, int n,
                                       const std::vector<int>& A_ids, const std::vector<int>& B_ids) {
    const uint64_t full_edges = (1ULL << (m * n)) - 1ULL;
    std::vector<std::vector<uint64_t>> line_em(M.nlines);
    uint64_t possible_all = 0ULL;

    for (int l = 0; l < M.nlines; ++l) {
        std::vector<int> ia, ib;
        for (int i = 0; i < m; ++i) if ((M.skels[A_ids[i]].used_lines >> l) & 1U) ia.push_back(i);
        for (int j = 0; j < n; ++j) if ((M.skels[B_ids[j]].used_lines >> l) & 1U) ib.push_back(j);
        if (ia.empty() && ib.empty()) continue;

        auto enum_disjoint_ivs = [&](const std::vector<int>& loc, const std::vector<int>& ids) {
            std::vector<std::vector<Interval1D>> res;
            std::vector<Interval1D> cur(loc.size());
            auto dfs = [&](auto& self, size_t idx) -> void {
                if (idx == loc.size()) {
                    res.push_back(cur);
                    return;
                }
                const auto& opts = M.skels[ids[loc[idx]]].opts_iv[l];
                for (const auto& iv : opts) {
                    bool ok = true;
                    for (size_t q = 0; q < idx; ++q) {
                        if (iv.overlaps(cur[q])) { ok = false; break; }
                    }
                    if (ok) {
                        cur[idx] = iv;
                        self(self, idx + 1);
                    }
                }
            };
            dfs(dfs, 0);
            // Keep inclusion-maximal interval vectors
            std::vector<std::vector<Interval1D>> max_res;
            for (const auto& v : res) {
                bool dom = false;
                for (const auto& w : res) {
                    if (&v == &w) continue;
                    bool all_sub = true, strict = false;
                    for (size_t q = 0; q < v.size(); ++q) {
                        if (!w[q].contains(v[q])) { all_sub = false; break; }
                        if (!(w[q] == v[q])) strict = true;
                    }
                    if (all_sub && strict) { dom = true; break; }
                }
                if (!dom) max_res.push_back(v);
            }
            return max_res;
        };

        std::vector<std::vector<Interval1D>> va, vb;
        if (!ia.empty()) {
            va = enum_disjoint_ivs(ia, A_ids);
            if (va.empty()) return false;
        }
        if (!ib.empty()) {
            vb = enum_disjoint_ivs(ib, B_ids);
            if (vb.empty()) return false;
        }
        if (ia.empty() || ib.empty()) {
            line_em[l] = {0ULL};
            continue;
        }

        std::vector<uint64_t> ems;
        for (const auto& ta : va) {
            for (const auto& tb : vb) {
                uint64_t em = 0ULL;
                for (size_t qa = 0; qa < ia.size(); ++qa) {
                    for (size_t qb = 0; qb < ib.size(); ++qb) {
                        if (ta[qa].overlaps(tb[qb])) {
                            em |= (1ULL << (ia[qa] * n + ib[qb]));
                        }
                    }
                }
                ems.push_back(em);
                possible_all |= em;
            }
        }
        std::sort(ems.begin(), ems.end());
        ems.erase(std::unique(ems.begin(), ems.end()), ems.end());
        line_em[l] = std::move(ems);
    }

    if (possible_all != full_edges) return false;
    std::vector<uint64_t> suf(M.nlines + 1, 0ULL);
    for (int l = M.nlines - 1; l >= 0; --l) {
        uint64_t u = suf[l + 1];
        for (uint64_t e : line_em[l]) u |= e;
        suf[l] = u;
    }
    auto search = [&](auto& self, int l, uint64_t cov) -> bool {
        if (cov == full_edges) return true;
        if ((cov | suf[l]) != full_edges || l == M.nlines) return false;
        if (line_em[l].empty()) return self(self, l + 1, cov);
        for (uint64_t e : line_em[l]) if (self(self, l + 1, cov | e)) return true;
        return false;
    };
    return search(search, 0, 0ULL);
}

// Compute trimmed max intervals of skeleton `sid` against already-chosen same-part skeletons `chosen` (excluding `skip_idx`)
static bool trimmed_max_ivs(const Engine2Model& M, int sid, const std::vector<int>& chosen, int skip_idx,
                            int min_len_req, std::array<Interval1D, 20>& out_ivs) {
    const auto& sk = M.skels[sid];
    int tot_len = 0;
    for (int l = 0; l < M.nlines; ++l) {
        out_ivs[l] = {0, 0};
        if (!((sk.used_lines >> l) & 1U)) continue;
        int best_len = -1;
        int ulo = 1000000, uhi = -1;
        for (const auto& iv : sk.opts_iv[l]) {
            bool ok = true;
            for (int q = 0; q < static_cast<int>(chosen.size()); ++q) {
                if (q == skip_idx) continue;
                const auto& civ = M.skels[chosen[q]].core_iv[l];
                if (civ.lo < civ.hi && iv.overlaps(civ)) { ok = false; break; }
            }
            if (ok) {
                ulo = std::min(ulo, iv.lo);
                uhi = std::max(uhi, iv.hi);
                best_len = std::max(best_len, iv.hi - iv.lo);
            }
        }
        if (best_len < 0) return false;
        out_ivs[l] = {ulo, uhi};
        tot_len += best_len;
    }
    return tot_len >= min_len_req;
}

static bool ivs_intersect(int nlines, const std::array<Interval1D, 20>& a, const std::array<Interval1D, 20>& b) {
    for (int l = 0; l < nlines; ++l) {
        if (a[l].lo < a[l].hi && b[l].lo < b[l].hi && a[l].overlaps(b[l])) return true;
    }
    return false;
}

bool run_engine2_afirst(int m, int n, int r, int c, int threads, double timeout_s,
                        uint64_t& out_a_nodes, uint64_t& out_b_nodes, uint64_t& out_leaves,
                        bool& out_timeout, double& out_sec) {
    auto t0 = std::chrono::steady_clock::now();
    const int min_len = std::min(m, n);
    const int max_budget = (4 * (m + n) - m * n) - (r + c);
    if (max_budget < 0) {
        out_a_nodes = 0; out_b_nodes = 0; out_leaves = 0; out_timeout = false; out_sec = 0.0;
        return false;
    }

    Engine2Model M = build_engine2_model(r, c, min_len, max_budget);
    const int S = static_cast<int>(M.skels.size());
    const uint32_t all_lines_mask = (1U << M.nlines) - 1U;

    // Build V_4 / Z_2 geometric orbits over ALL skeletons (NO Rarest-Line Partition!)
    std::vector<int> orb_of(S, -1);
    std::vector<int> orb_reps;
    for (int i = 0; i < S; ++i) {
        if (M.skels[i].max_total_len < n || orb_of[i] != -1) continue;
        int oid = static_cast<int>(orb_reps.size());
        orb_reps.push_back(i);
        for (int s = 0; s < M.nsyms; ++s) {
            int img = M.sym_map[i][s];
            if (M.skels[img].max_total_len >= n && orb_of[img] == -1) orb_of[img] = oid;
        }
    }
    const int num_orbits = static_cast<int>(orb_reps.size());

    std::atomic<bool> found_sat{false};
    std::atomic<bool> timed_out{false};
    std::atomic<int> next_orb{0};
    std::atomic<int> done_orbs{0};
    std::atomic<uint64_t> tot_anodes{0}, tot_bnodes{0}, tot_leaves{0};

    auto worker = [&]() {
        uint64_t loc_anodes = 0, loc_bnodes = 0, loc_leaves = 0;

        while (!found_sat.load(std::memory_order_relaxed) && !timed_out.load(std::memory_order_relaxed)) {
            int oid = next_orb.fetch_add(1, std::memory_order_relaxed);
            if (oid >= num_orbits) break;
            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= timeout_s) {
                timed_out.store(true, std::memory_order_relaxed);
                break;
            }

            int a0 = orb_reps[oid];
            int bud0 = max_budget - M.skels[a0].def;
            if (bud0 < 0) {
                done_orbs.fetch_add(1, std::memory_order_relaxed);
                continue;
            }

            // Initial A candidates (strictly ordered to form canonical m-subsets of A!)
            std::vector<int> A_cur = {a0};
            A_cur.reserve(m);

            std::vector<int> P0, T0;
            for (int i = 0; i < S; ++i) {
                if (M.skels[i].max_total_len >= n && orb_of[i] >= oid && i > a0) {
                    if (M.skels[i].def <= bud0 && M.core_compat[a0][i]) P0.push_back(i);
                }
                if (M.skels[i].max_total_len >= m) {
                    if (m == n && orb_of[i] != -1 && orb_of[i] < oid) continue;
                    if (M.skels[i].def + M.min_dup_cost[a0][i] <= bud0 && M.max_adj[a0][i]) T0.push_back(i);
                }
            }

            // Stage 2: Bron-Kerbosch n-clique search over T_final once all m skeletons of A are fixed!
            auto solve_B_cliques = [&](const std::vector<int>& T_final,
                                       const std::array<std::array<Interval1D, 20>, 8>& trimA,
                                       int rem_bud_after_A, uint32_t linesA) -> bool {
                // Filter T_final against all m trimmed A intervals and budget
                struct BCand {
                    int id;
                    int cost;
                    std::array<Interval1D, 20> tr;
                };
                std::vector<BCand> cands;
                cands.reserve(T_final.size());
                std::vector<int> empty_vec;
                for (int b_id : T_final) {
                    int cost = M.skels[b_id].def;
                    for (int i = 0; i < m; ++i) cost += M.min_dup_cost[A_cur[i]][b_id];
                    if (cost > rem_bud_after_A) continue;
                    std::array<Interval1D, 20> trB;
                    if (!trimmed_max_ivs(M, b_id, empty_vec, -1, m, trB)) continue;
                    bool ok = true;
                    for (int i = 0; i < m; ++i) {
                        if (!ivs_intersect(M.nlines, trimA[i], trB)) { ok = false; break; }
                    }
                    if (ok) cands.push_back({b_id, cost, trB});
                }
                if (static_cast<int>(cands.size()) < n) return false;

                // Check every line not in linesA is touchable by cands, and line capacities >= m*n!
                uint32_t linesB = 0;
                int a_cnt[20] = {0}, b_avail[20] = {0};
                for (int a_id : A_cur) {
                    for (int l = 0; l < M.nlines; ++l) if ((M.skels[a_id].used_lines >> l) & 1U) a_cnt[l]++;
                }
                for (const auto& bc : cands) {
                    linesB |= M.skels[bc.id].used_lines;
                    for (int l = 0; l < M.nlines; ++l) if ((M.skels[bc.id].used_lines >> l) & 1U) b_avail[l]++;
                }
                if ((linesA | linesB) != all_lines_mask) return false;
                int cap = 0;
                for (int l = 0; l < M.nlines; ++l) {
                    int bm = std::min(n, b_avail[l]);
                    if (a_cnt[l] > 0 && bm > 0) cap += std::min(a_cnt[l] + bm - 1, a_cnt[l] * bm);
                }
                if (cap < m * n) return false;

                std::vector<int> B_cur;
                B_cur.reserve(n);
                auto bk = [&](auto& self, const std::vector<int>& pool_idx, int rbud, uint32_t covL) -> bool {
                    ++loc_bnodes;
                    int need = n - static_cast<int>(B_cur.size());
                    if (need == 0) {
                        if (covL != all_lines_mask) return false;
                        // Verify mutual trimmed intersection of B_cur against A_cur
                        for (int j = 0; j < n; ++j) {
                            std::array<Interval1D, 20> trB;
                            if (!trimmed_max_ivs(M, B_cur[j], B_cur, j, m, trB)) return false;
                            for (int i = 0; i < m; ++i) {
                                if (!ivs_intersect(M.nlines, trimA[i], trB)) return false;
                            }
                        }
                        ++loc_leaves;
                        if (check_1d_intervals_engine2(M, m, n, A_cur, B_cur)) {
                            found_sat.store(true, std::memory_order_relaxed);
                            return true;
                        }
                        return false;
                    }
                    if (static_cast<int>(pool_idx.size()) < need) return false;

                    uint32_t availL = covL;
                    for (int idx : pool_idx) availL |= M.skels[cands[idx].id].used_lines;
                    if (availL != all_lines_mask) return false;

                    for (size_t p = 0; p + need <= pool_idx.size(); ++p) {
                        int ci = pool_idx[p];
                        if (cands[ci].cost > rbud) continue;
                        int bid = cands[ci].id;
                        int nbud = rbud - cands[ci].cost;

                        std::vector<int> npool;
                        npool.reserve(pool_idx.size() - p - 1);
                        for (size_t q = p + 1; q < pool_idx.size(); ++q) {
                            int cj = pool_idx[q];
                            if (cands[cj].cost <= nbud && M.core_compat[bid][cands[cj].id]) {
                                npool.push_back(cj);
                            }
                        }
                        if (static_cast<int>(npool.size()) < need - 1) continue;

                        B_cur.push_back(bid);
                        if (self(self, npool, nbud, covL | M.skels[bid].used_lines)) return true;
                        B_cur.pop_back();
                        if (found_sat.load(std::memory_order_relaxed) || timed_out.load(std::memory_order_relaxed)) return false;
                    }
                    return false;
                };

                std::vector<int> init_pool(cands.size());
                for (size_t i = 0; i < cands.size(); ++i) init_pool[i] = static_cast<int>(i);
                return bk(bk, init_pool, rem_bud_after_A, linesA);
            };

            // Stage 1: Pure A-First Depth-m Search!
            auto dfs_A = [&](auto& self, const std::vector<int>& P, const std::vector<int>& T,
                             int rbud, uint32_t linesA) -> bool {
                ++loc_anodes;
                if ((loc_anodes & 2047ULL) == 0ULL) {
                    if (found_sat.load(std::memory_order_relaxed) || timed_out.load(std::memory_order_relaxed)) return false;
                    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= timeout_s) {
                        timed_out.store(true, std::memory_order_relaxed);
                        return false;
                    }
                }

                const int kA = static_cast<int>(A_cur.size());
                const int remA = m - kA;

                // Compute trimmed A intervals so far!
                std::array<std::array<Interval1D, 20>, 8> trimA{};
                for (int i = 0; i < kA; ++i) {
                    if (!trimmed_max_ivs(M, A_cur[i], A_cur, i, n, trimA[i])) return false;
                }

                if (remA == 0) {
                    return solve_B_cliques(T, trimA, rbud, linesA);
                }
                if (static_cast<int>(P.size()) < remA || static_cast<int>(T.size()) < n) return false;

                // Check each chosen A_cur[i] has >= n total unit-length overlap with union of T!
                std::array<std::vector<uint8_t>, 20> t_cov_unit;
                for (int l = 0; l < M.nlines; ++l) t_cov_unit[l].assign(36, 0);
                uint32_t linesT = 0;
                for (int bid : T) {
                    linesT |= M.skels[bid].used_lines;
                    for (int l = 0; l < M.nlines; ++l) {
                        const auto& iv = M.skels[bid].max_iv[l];
                        for (int u = iv.lo; u < iv.hi; ++u) t_cov_unit[l][u] = 1;
                    }
                }
                for (int i = 0; i < kA; ++i) {
                    int hits = 0;
                    for (int l = 0; l < M.nlines; ++l) {
                        for (int u = trimA[i][l].lo; u < trimA[i][l].hi; ++u) hits += t_cov_unit[l][u];
                    }
                    if (hits < n) return false;
                }

                uint32_t linesP = 0;
                for (int aid : P) linesP |= M.skels[aid].used_lines;
                if ((linesA | linesP | linesT) != all_lines_mask) return false;

                // Line capacity bound
                int sum_aH = 0, add_aH = 0, sum_aV = 0, add_aV = 0;
                int add_bH = 0, add_bV = 0, tot_cap = 0;
                for (int l = 0; l < M.nlines; ++l) {
                    int ac = 0, ap = 0, bt = 0;
                    for (int aid : A_cur) if ((M.skels[aid].used_lines >> l) & 1U) ++ac;
                    for (int aid : P) if ((M.skels[aid].used_lines >> l) & 1U) ++ap;
                    for (int bid : T) if ((M.skels[bid].used_lines >> l) & 1U) ++bt;
                    int amax = ac + std::min(remA, ap);
                    int bmax = std::min(n, bt);
                    if (amax + bmax == 0) return false;
                    if (amax > 0 && bmax > 0) tot_cap += std::min(amax + bmax - 1, amax * bmax);
                    if (l < r) { sum_aH += ac; add_aH += std::min(remA, ap); add_bH += bmax; }
                    else { sum_aV += ac; add_aV += std::min(remA, ap); add_bV += bmax; }
                }
                if (tot_cap < m * n) return false;
                int max_eh = std::max(0, sum_aH + std::min(2 * remA, add_aH) + std::min(2 * n, add_bH) - r);
                int max_ev = std::max(0, sum_aV + std::min(2 * remA, add_aV) + std::min(2 * n, add_bV) - c);
                if (max_eh + max_ev < m * n) return false;

                for (size_t idx = 0; idx + remA <= P.size(); ++idx) {
                    int apick = P[idx];
                    int def_a = M.skels[apick].def;
                    if (def_a > rbud) continue;
                    int nbud = rbud - def_a;

                    // Filter T: must intersect apick and have cumulative min_dup_cost <= nbud!
                    std::vector<int> nT;
                    nT.reserve(T.size());
                    for (int bid : T) {
                        if (!M.max_adj[apick][bid]) continue;
                        int cost_b = M.skels[bid].def + M.min_dup_cost[apick][bid];
                        for (int prev_a : A_cur) cost_b += M.min_dup_cost[prev_a][bid];
                        if (cost_b <= nbud) nT.push_back(bid);
                    }
                    if (static_cast<int>(nT.size()) < n) continue;

                    // Filter remaining P[idx+1..]: core-compatible with apick and def <= nbud
                    std::vector<int> nP;
                    nP.reserve(P.size() - idx - 1);
                    for (size_t q = idx + 1; q < P.size(); ++q) {
                        int a2 = P[q];
                        if (M.skels[a2].def <= nbud && M.core_compat[apick][a2]) nP.push_back(a2);
                    }
                    if (static_cast<int>(nP.size()) < remA - 1) continue;

                    A_cur.push_back(apick);
                    if (self(self, nP, nT, nbud, linesA | M.skels[apick].used_lines)) return true;
                    A_cur.pop_back();
                    if (found_sat.load(std::memory_order_relaxed) || timed_out.load(std::memory_order_relaxed)) return false;
                }
                return false;
            };

            dfs_A(dfs_A, P0, T0, bud0, M.skels[a0].used_lines);
            if (!timed_out.load(std::memory_order_relaxed) && !found_sat.load(std::memory_order_relaxed)) {
                done_orbs.fetch_add(1, std::memory_order_relaxed);
            }
        }

        tot_anodes.fetch_add(loc_anodes, std::memory_order_relaxed);
        tot_bnodes.fetch_add(loc_bnodes, std::memory_order_relaxed);
        tot_leaves.fetch_add(loc_leaves, std::memory_order_relaxed);
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    out_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    out_a_nodes = tot_anodes.load();
    out_b_nodes = tot_bnodes.load();
    out_leaves = tot_leaves.load();
    bool incomplete = (!found_sat.load()) && (timed_out.load() || done_orbs.load() != num_orbits);
    out_timeout = incomplete;
    std::printf("  [Engine2] (r=%2d, c=%2d) |Skel|=%4zu, V4_orbits=%3d/%3d, budget=%2d -> %s in %.4fs (A_nodes=%llu, B_nodes=%llu, leaves=%llu)\n",
                r, c, M.skels.size(), done_orbs.load(), num_orbits, max_budget,
                found_sat.load() ? "SAT" : (incomplete ? "TIMEOUT" : "UNSAT"),
                out_sec,
                static_cast<unsigned long long>(out_a_nodes),
                static_cast<unsigned long long>(out_b_nodes),
                static_cast<unsigned long long>(out_leaves));
    std::fflush(stdout);
    return found_sat.load();
}

int main(int argc, char** argv) {
    bool quick = (argc >= 2 && std::strcmp(argv[1], "--quick-verify") == 0);
    uint64_t an = 0, bn = 0, lv = 0; bool to = false; double sc = 0;

    if (quick) {
        std::printf("=== Engine 2 Quick Active Verification ===\n");
        // Forced-timeout negative test: must detect incomplete run (`to == true`) rather than claiming UNSAT!
        bool ft_sat = run_engine2_afirst(6, 6, 6, 6, 1, 0.0001, an, bn, lv, to, sc);
        if (ft_sat || !to) {
            std::fprintf(stderr, "FATAL Engine2: forced-timeout self-test failed!\n");
            return 2;
        }
        if (!run_engine2_afirst(4, 6, 5, 5, 20, 30.0, an, bn, lv, to, sc) || to) return 1;
        if (!run_engine2_afirst(5, 5, 6, 5, 20, 30.0, an, bn, lv, to, sc) || to) return 1;
        for (auto [r, c] : std::vector<std::pair<int, int>>{{4, 4}, {7, 3}, {9, 3}, {10, 2}}) {
            if (run_engine2_afirst(6, 6, r, c, 20, 30.0, an, bn, lv, to, sc) || to) return 1;
        }
        std::printf("ENGINE2_QUICK_VERIFY_OK\n");
        return 0;
    }

    std::printf("=== Engine 2 (A-First Bron-Kerbosch) Positive Controls ===\n");
    if (!run_engine2_afirst(4, 6, 5, 5, 20, 60.0, an, bn, lv, to, sc) || to) return 1;
    if (!run_engine2_afirst(5, 5, 6, 5, 20, 60.0, an, bn, lv, to, sc) || to) return 1;
    if (!run_engine2_afirst(5, 6, 6, 6, 20, 60.0, an, bn, lv, to, sc) || to) return 1;

    std::printf("\n=== Engine 2 Distinct Exhaustive Verification of All 25 K_{6,6} Topologies ===\n");
    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::pair<int, int>> pairs;
    for (int sum = 4; sum <= 12; ++sum) {
        for (int c = 2; c <= sum / 2; ++c) {
            int r = sum - c;
            if (std::min(24 - r, 11 * r) + std::min(24 - c, 11 * c) >= 36) pairs.push_back({r, c});
        }
    }
    uint64_t tot_a = 0, tot_b = 0, tot_l = 0;
    int sat_cnt = 0, to_cnt = 0;
    for (auto [r, c] : pairs) {
        if (run_engine2_afirst(6, 6, r, c, 20, 1800.0, an, bn, lv, to, sc)) ++sat_cnt;
        if (to) ++to_cnt;
        tot_a += an; tot_b += bn; tot_l += lv;
    }
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("\n=== ENGINE 2 SUMMARY: pairs=%zu, SAT=%d, TIMEOUT=%d, A_nodes=%llu, B_nodes=%llu, leaves=%llu, elapsed=%.3fs ===\n",
                pairs.size(), sat_cnt, to_cnt,
                static_cast<unsigned long long>(tot_a),
                static_cast<unsigned long long>(tot_b),
                static_cast<unsigned long long>(tot_l), el);
    return (to_cnt == 0) ? 0 : 2;
}
