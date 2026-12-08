// Exact exhaustive enumerator of canonical Active-Line Skeletons for neos-3603137-hoteo (K_{4,5} B_2-EPG on 8x8 grid)
// Enforces ONLY 100% mathematically sound necessary conditions (S1..S4) with zero heuristic pruning.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

struct Sig {
    uint8_t h_mask; // subset of [0..LH-1], popcount <= 2
    uint8_t v_mask; // subset of [0..LV-1], popcount <= 2
    uint8_t cnt;    // popcount(h_mask) + popcount(v_mask) in {1, 2, 3}
    uint8_t def;    // 3 - cnt in {0, 1, 2}
    // For 3-active VHV (pop(h)==1, pop(v)==2): row r, col interval [c1, c2]
    bool is_3vhv;
    int r_vhv, c1_vhv, c2_vhv;
    // For 3-active HVH (pop(h)==2, pop(v)==1): col c, row interval [r1, r2]
    bool is_3hvh;
    int c_hvh, r1_hvh, r2_hvh;
};

inline int pop8(uint8_t x) { return __builtin_popcount(unsigned(x)); }

struct PairCount {
    int LH, LV;
    uint64_t a_tuples = 0;
    uint64_t ab_skeletons_raw = 0;
    uint64_t ab_skeletons_canon = 0;
    uint64_t ab_flow_feasible = 0;
};

// Check if the 20 edges of K_{4,5} can be assigned to shared active lines l in [0..LH+LV-1]
// such that each line l gets <= cap[l] edges AND on each line l the assigned subgraph is ACYCLIC (a forest)
// AND respects fixed 3-VHV / 3-HVH interval overlaps!
bool check_edge_assignment_and_forest(
    int LH, int LV,
    const std::vector<Sig>& sigs,
    const std::array<int, 4>& A,
    const std::array<int, 5>& B,
    const std::vector<int>& line_cap
) {
    int L = LH + LV;
    // Build allowed lines for each of the 20 edges e = (i, j) (i in 0..3, j in 0..4)
    std::array<uint16_t, 20> allowed{};
    for (int i = 0; i < 4; ++i) {
        const Sig& sa = sigs[A[i]];
        for (int j = 0; j < 5; ++j) {
            const Sig& sb = sigs[B[j]];
            uint16_t hm = sa.h_mask & sb.h_mask;
            uint16_t vm = sa.v_mask & sb.v_mask;
            // Refine: if BOTH sa and sb are 3-VHV on row r, their H2 segments on row r are FIXED to [c1, c2]!
            // They can share an edge on row r ONLY IF max(c1_a, c1_b) < min(c2_a, c2_b)!
            if (sa.is_3vhv && sb.is_3vhv && sa.r_vhv == sb.r_vhv) {
                if (std::max(sa.c1_vhv, sb.c1_vhv) >= std::min(sa.c2_vhv, sb.c2_vhv)) {
                    hm &= ~(1u << sa.r_vhv);
                }
            }
            // Symmetrically if BOTH sa and sb are 3-HVH on col c:
            if (sa.is_3hvh && sb.is_3hvh && sa.c_hvh == sb.c_hvh) {
                if (std::max(sa.r1_hvh, sb.r1_hvh) >= std::min(sa.r2_hvh, sb.r2_hvh)) {
                    vm &= ~(1u << sa.c_hvh);
                }
            }
            uint16_t mask = hm | (vm << LH);
            if (mask == 0) return false;
            allowed[i * 5 + j] = mask;
        }
    }

    // Order the 20 edges by fewest allowed lines first!
    std::array<int, 20> order;
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](int e1, int e2) {
        return __builtin_popcount(allowed[e1]) < __builtin_popcount(allowed[e2]);
    });

    std::vector<int> rem_cap = line_cap;
    int total_rem_cap = 0;
    for (int c : rem_cap) total_rem_cap += c;
    if (total_rem_cap < 20) return false;

    // Per line l: union-find over 9 vertices (0..3 = A, 4..8 = B) to prevent cycles (C_4, C_6, C_8) on line l!
    // Wait: if two vertices STILL overlap on line l even if we don't "count" the edge there, that only ADDS an edge to G_l,
    // which would STILL have to be acyclic if G_l itself is acyclic — so requiring the chosen 20-edge subgraph on line l
    // to be acyclic is 100% a necessary condition (a subgraph of a forest is ALWAYS a forest!).
    std::vector<std::array<uint8_t, 9>> uf(L);
    for (int l = 0; l < L; ++l) {
        for (int v = 0; v < 9; ++v) uf[l][v] = v;
    }

    auto find_root = [](const std::array<uint8_t, 9>& p, int x) {
        while (p[x] != x) x = p[x];
        return x;
    };

    auto dfs = [&](auto& self, int idx) -> bool {
        if (idx == 20) return true;
        int e = order[idx];
        int u = e / 5;
        int w = 4 + (e % 5);
        uint16_t m = allowed[e];
        while (m) {
            int l = __builtin_ctz(m);
            m &= (m - 1);
            if (rem_cap[l] <= 0) continue;
            int ru = find_root(uf[l], u);
            int rw = find_root(uf[l], w);
            if (ru == rw) continue; // Cycle on 1D line l is impossible!
            uint8_t old_parent = uf[l][ru];
            uf[l][ru] = rw;
            rem_cap[l]--;
            if (self(self, idx + 1)) return true;
            rem_cap[l]++;
            uf[l][ru] = old_parent;
        }
        return false;
    };

    return dfs(dfs, 0);
}

PairCount solve_pair(int LH, int LV) {
    PairCount res{LH, LV};
    int max_def = 7 - (LH + LV);

    // Build all valid single-path signatures for (LH, LV)
    std::vector<Sig> sigs;
    for (int hm = 0; hm < (1 << LH); ++hm) {
        int ph = pop8(hm);
        if (ph > 2) continue;
        for (int vm = 0; vm < (1 << LV); ++vm) {
            int pv = pop8(vm);
            if (pv > 2) continue;
            int tot = ph + pv;
            if (tot < 1 || tot > 3) continue;
            int d = 3 - tot;
            if (d > max_def) continue; // Even a single path can't exceed total deficiency budget!
            Sig s{};
            s.h_mask = hm;
            s.v_mask = vm;
            s.cnt = tot;
            s.def = d;
            s.is_3vhv = (ph == 1 && pv == 2);
            if (s.is_3vhv) {
                s.r_vhv = __builtin_ctz(hm);
                s.c1_vhv = __builtin_ctz(vm);
                s.c2_vhv = 31 - __builtin_clz(vm);
            }
            s.is_3hvh = (ph == 2 && pv == 1);
            if (s.is_3hvh) {
                s.c_hvh = __builtin_ctz(vm);
                s.r1_hvh = __builtin_ctz(hm);
                s.r2_hvh = 31 - __builtin_clz(hm);
            }
            sigs.push_back(s);
        }
    }

    int NS = int(sigs.size());
    // Precompute same-part pairwise compatibility between two signatures s1, s2!
    // Condition S4:
    // - Two 3-VHV paths in the SAME part on the SAME row r CANNOT have overlapping [c1, c2]!
    // - Two 3-HVH paths in the SAME part on the SAME col c CANNOT have overlapping [r1, r2]!
    std::vector<std::vector<uint8_t>> compat_same(NS, std::vector<uint8_t>(NS, 1));
    for (int i = 0; i < NS; ++i) {
        for (int j = 0; j < NS; ++j) {
            const Sig& a = sigs[i];
            const Sig& b = sigs[j];
            if (a.is_3vhv && b.is_3vhv && a.r_vhv == b.r_vhv) {
                if (std::max(a.c1_vhv, b.c1_vhv) < std::min(a.c2_vhv, b.c2_vhv)) {
                    compat_same[i][j] = 0;
                }
            }
            if (a.is_3hvh && b.is_3hvh && a.c_hvh == b.c_hvh) {
                if (std::max(a.r1_hvh, b.r1_hvh) < std::min(a.r2_hvh, b.r2_hvh)) {
                    compat_same[i][j] = 0;
                }
            }
        }
    }

    // Precompute signature permutation table under D_4 symmetries that preserve (LH, LV):
    // Row reversal: r -> LH - 1 - r
    // Col reversal: c -> LV - 1 - c
    // If LH == LV: Transpose H <-> V!
    auto find_sig_idx = [&](uint8_t hm, uint8_t vm) -> int {
        for (int i = 0; i < NS; ++i) {
            if (sigs[i].h_mask == hm && sigs[i].v_mask == vm) return i;
        }
        return -1;
    };
    std::vector<std::vector<int>> sym_maps;
    for (int rev_r = 0; rev_r < 2; ++rev_r) {
        for (int rev_c = 0; rev_c < 2; ++rev_c) {
            for (int tr = 0; tr < (LH == LV ? 2 : 1); ++tr) {
                if (rev_r == 0 && rev_c == 0 && tr == 0) continue;
                std::vector<int> mp(NS);
                for (int i = 0; i < NS; ++i) {
                    uint8_t hm = sigs[i].h_mask;
                    uint8_t vm = sigs[i].v_mask;
                    uint8_t nh = 0, nv = 0;
                    for (int r = 0; r < LH; ++r) if (hm & (1 << r)) nh |= (1 << (rev_r ? (LH - 1 - r) : r));
                    for (int c = 0; c < LV; ++c) if (vm & (1 << c)) nv |= (1 << (rev_c ? (LV - 1 - c) : c));
                    if (tr) std::swap(nh, nv);
                    mp[i] = find_sig_idx(nh, nv);
                }
                sym_maps.push_back(std::move(mp));
            }
        }
    }

    // Enumerate A = (a0 <= a1 <= a2 <= a3) with sum(def) <= max_def, pairwise compat_same,
    // AND every active line l in 0..LH+LV-1 MUST be visited by at least ONE path in A!
    uint8_t all_h = (1u << LH) - 1;
    uint8_t all_v = (1u << LV) - 1;

    std::array<int, 4> A;
    std::array<int, 5> B;

    for (int i0 = 0; i0 < NS; ++i0) {
        int d0 = sigs[i0].def;
        if (d0 > max_def) continue;
        A[0] = i0;
        for (int i1 = i0; i1 < NS; ++i1) {
            int d1 = d0 + sigs[i1].def;
            if (d1 > max_def || !compat_same[i0][i1]) continue;
            A[1] = i1;
            for (int i2 = i1; i2 < NS; ++i2) {
                int d2 = d1 + sigs[i2].def;
                if (d2 > max_def || !compat_same[i0][i2] || !compat_same[i1][i2]) continue;
                A[2] = i2;
                for (int i3 = i2; i3 < NS; ++i3) {
                    int dA = d2 + sigs[i3].def;
                    if (dA > max_def || !compat_same[i0][i3] || !compat_same[i1][i3] || !compat_same[i2][i3]) continue;
                    if ((sigs[i0].h_mask | sigs[i1].h_mask | sigs[i2].h_mask | sigs[i3].h_mask) != all_h) continue;
                    if ((sigs[i0].v_mask | sigs[i1].v_mask | sigs[i2].v_mask | sigs[i3].v_mask) != all_v) continue;
                    A[3] = i3;
                    res.a_tuples++;

                    int rem_def = max_def - dA;
                    // Build eligible B signatures for this A:
                    // Must have def <= rem_def AND must share at least 1 active line with EACH of A[0..3]!
                    std::vector<int> b_cand;
                    for (int j = 0; j < NS; ++j) {
                        if (sigs[j].def > rem_def) continue;
                        bool hits_all = true;
                        for (int k = 0; k < 4; ++k) {
                            if (((sigs[j].h_mask & sigs[A[k]].h_mask) == 0) &&
                                ((sigs[j].v_mask & sigs[A[k]].v_mask) == 0)) {
                                hits_all = false;
                                break;
                            }
                        }
                        if (hits_all) b_cand.push_back(j);
                    }
                    int NB = int(b_cand.size());
                    if (NB == 0) continue;

                    // Precompute active-line counts a_cnt[l] for A
                    std::vector<int> a_cnt(LH + LV, 0);
                    for (int k = 0; k < 4; ++k) {
                        for (int r = 0; r < LH; ++r) if (sigs[A[k]].h_mask & (1 << r)) a_cnt[r]++;
                        for (int c = 0; c < LV; ++c) if (sigs[A[k]].v_mask & (1 << c)) a_cnt[LH + c]++;
                    }

                    // Enumerate B = (b0 <= b1 <= b2 <= b3 <= b4) from b_cand
                    for (int q0 = 0; q0 < NB; ++q0) {
                        int b0 = b_cand[q0];
                        int db0 = sigs[b0].def;
                        if (db0 > rem_def) continue;
                        B[0] = b0;
                        for (int q1 = q0; q1 < NB; ++q1) {
                            int b1 = b_cand[q1];
                            int db1 = db0 + sigs[b1].def;
                            if (db1 > rem_def || !compat_same[b0][b1]) continue;
                            B[1] = b1;
                            for (int q2 = q1; q2 < NB; ++q2) {
                                int b2 = b_cand[q2];
                                int db2 = db1 + sigs[b2].def;
                                if (db2 > rem_def || !compat_same[b0][b2] || !compat_same[b1][b2]) continue;
                                B[2] = b2;
                                for (int q3 = q2; q3 < NB; ++q3) {
                                    int b3 = b_cand[q3];
                                    int db3 = db2 + sigs[b3].def;
                                    if (db3 > rem_def || !compat_same[b0][b3] || !compat_same[b1][b3] || !compat_same[b2][b3]) continue;
                                    B[3] = b3;
                                    for (int q4 = q3; q4 < NB; ++q4) {
                                        int b4 = b_cand[q4];
                                        int db4 = db3 + sigs[b4].def;
                                        if (db4 > rem_def || !compat_same[b0][b4] || !compat_same[b1][b4] || !compat_same[b2][b4] || !compat_same[b3][b4]) continue;
                                        if ((sigs[b0].h_mask | sigs[b1].h_mask | sigs[b2].h_mask | sigs[b3].h_mask | sigs[b4].h_mask) != all_h) continue;
                                        if ((sigs[b0].v_mask | sigs[b1].v_mask | sigs[b2].v_mask | sigs[b3].v_mask | sigs[b4].v_mask) != all_v) continue;
                                        B[4] = b4;

                                        // Line capacity check
                                        std::vector<int> lcap(LH + LV, 0);
                                        int cap_sum = 0;
                                        for (int r = 0; r < LH; ++r) {
                                            int bc = 0;
                                            for (int k = 0; k < 5; ++k) if (sigs[B[k]].h_mask & (1 << r)) bc++;
                                            lcap[r] = std::min({7, a_cnt[r] + bc - 1, a_cnt[r] * bc});
                                            cap_sum += lcap[r];
                                        }
                                        for (int c = 0; c < LV; ++c) {
                                            int bc = 0;
                                            for (int k = 0; k < 5; ++k) if (sigs[B[k]].v_mask & (1 << c)) bc++;
                                            lcap[LH + c] = std::min({7, a_cnt[LH + c] + bc - 1, a_cnt[LH + c] * bc});
                                            cap_sum += lcap[LH + c];
                                        }
                                        if (cap_sum < 20) continue;
                                        res.ab_skeletons_raw++;

                                        // Symmetry canonicality under D_4
                                        bool is_canon = true;
                                        for (auto const& mp : sym_maps) {
                                            std::array<int, 4> As{mp[A[0]], mp[A[1]], mp[A[2]], mp[A[3]]};
                                            std::sort(As.begin(), As.end());
                                            if (As < A) { is_canon = false; break; }
                                            if (As == A) {
                                                std::array<int, 5> Bs{mp[B[0]], mp[B[1]], mp[B[2]], mp[B[3]], mp[B[4]]};
                                                std::sort(Bs.begin(), Bs.end());
                                                if (Bs < B) { is_canon = false; break; }
                                            }
                                        }
                                        if (!is_canon) continue;
                                        res.ab_skeletons_canon++;

                                        if (check_edge_assignment_and_forest(LH, LV, sigs, A, B, lcap)) {
                                            res.ab_flow_feasible++;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return res;
}

int main() {
    std::vector<std::pair<int, int>> pairs = {
        {2, 1}, {2, 2}, {3, 1}, {3, 2}, {3, 3},
        {4, 1}, {4, 2}, {4, 3}, {5, 1}, {5, 2}, {6, 1}
    };
    uint64_t tot_canon = 0, tot_flow = 0;
    for (auto [lh, lv] : pairs) {
        auto r = solve_pair(lh, lv);
        tot_canon += r.ab_skeletons_canon;
        tot_flow += r.ab_flow_feasible;
        std::cout << "(LH=" << lh << ", LV=" << lv << "): A_tuples=" << r.a_tuples
                  << " raw=" << r.ab_skeletons_raw
                  << " canon=" << r.ab_skeletons_canon
                  << " forest_feasible=" << r.ab_flow_feasible << std::endl;
    }
    std::cout << "TOTAL canonical skeletons: " << tot_canon
              << " | TOTAL forest-feasible skeletons: " << tot_flow << std::endl;
    return 0;
}
