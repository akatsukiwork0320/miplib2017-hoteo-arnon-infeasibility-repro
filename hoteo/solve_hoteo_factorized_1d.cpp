// Exact 20-thread Skeleton-Conditioned X-perp-Y 1D Factorized Solver for B_2-EPG K_{MA, MB} on {1..G}^2
// Theoretical basis: Paper.12 (Minimal Sufficient Quotient) + Paper.14 (Conditional X-perp-Y Factorization) + Paper.I1.
// Zero heuristic pruning: 100% exhaustive over all D_4-canonical active-line skeletons and all 1D realizations.
// Built-in exact 128-bit grid-edge witness verifier prevents any false SAT.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <vector>

using Bit1024 = std::array<uint64_t, 16>;

struct Polyline {
    int ori; // 1 = HVH (y4=y2), 0 = VHV (x0=x1)
    int x0, x1, x3;
    int y0, y2, y4;
};

inline Bit1024 make_grid_mask(int G, int x0, int x1, int x3, int y0, int y2, int y4) {
    int E = G - 1;
    Bit1024 m{};
    auto set_bit = [&](int idx) { m[idx >> 6] |= (1ULL << (idx & 63)); };
    auto add_h = [&](int y, int a, int b) {
        if (a == b) return;
        if (a > b) std::swap(a, b);
        for (int k = a; k < b; ++k) set_bit((y - 1) * E + (k - 1));
    };
    auto add_v = [&](int x, int a, int b) {
        if (a == b) return;
        if (a > b) std::swap(a, b);
        for (int k = a; k < b; ++k) set_bit(G * E + (x - 1) * E + (k - 1));
    };
    add_h(y0, x0, x1);
    add_h(y2, x1, x3);
    add_v(x1, y0, y2);
    add_v(x3, y2, y4);
    return m;
}

inline bool intersects_1024(const Bit1024& a, const Bit1024& b) {
    for (int w = 0; w < 16; ++w) if ((a[w] & b[w]) != 0) return true;
    return false;
}

bool verify_witness_exact(int G, int MA, int MB, const std::vector<Polyline>& A, const std::vector<Polyline>& B) {
    if (int(A.size()) != MA || int(B.size()) != MB) return false;
    auto chk_c = [&](int v) { return v >= 1 && v <= G; };
    std::vector<Bit1024> mA(MA), mB(MB);
    for (int i = 0; i < MA; ++i) {
        const auto& p = A[i];
        if (!chk_c(p.x0) || !chk_c(p.x1) || !chk_c(p.x3) || !chk_c(p.y0) || !chk_c(p.y2) || !chk_c(p.y4)) return false;
        if (p.ori == 1 && p.y4 != p.y2) return false;
        if (p.ori == 0 && p.x0 != p.x1) return false;
        mA[i] = make_grid_mask(G, p.x0, p.x1, p.x3, p.y0, p.y2, p.y4);
    }
    for (int j = 0; j < MB; ++j) {
        const auto& p = B[j];
        if (!chk_c(p.x0) || !chk_c(p.x1) || !chk_c(p.x3) || !chk_c(p.y0) || !chk_c(p.y2) || !chk_c(p.y4)) return false;
        if (p.ori == 1 && p.y4 != p.y2) return false;
        if (p.ori == 0 && p.x0 != p.x1) return false;
        mB[j] = make_grid_mask(G, p.x0, p.x1, p.x3, p.y0, p.y2, p.y4);
    }
    for (int i = 0; i < MA; ++i)
        for (int i2 = i + 1; i2 < MA; ++i2)
            if (intersects_1024(mA[i], mA[i2])) return false;
    for (int j = 0; j < MB; ++j)
        for (int j2 = j + 1; j2 < MB; ++j2)
            if (intersects_1024(mB[j], mB[j2])) return false;
    for (int i = 0; i < MA; ++i)
        for (int j = 0; j < MB; ++j)
            if (!intersects_1024(mA[i], mB[j])) return false;
    return true;
}

struct Sig {
    uint16_t h_mask;
    uint16_t v_mask;
    uint8_t cnt;
    uint8_t def;
    bool is_3vhv;
    int r_vhv, c1_vhv, c2_vhv;
    bool is_3hvh;
    int c_hvh, r1_hvh, r2_hvh;
};

struct Skeleton {
    int LH, LV;
    std::vector<int> A; // size MA
    std::vector<int> B; // size MB
};

// Keep only bitwise-maximal 32-bit edge masks
void add_maximal_mask(std::vector<uint32_t>& vec, uint32_t m) {
    for (uint32_t x : vec) {
        if ((x & m) == m) return; // m is a subset of existing x
    }
    size_t write_i = 0;
    for (size_t i = 0; i < vec.size(); ++i) {
        if ((vec[i] & m) != vec[i]) {
            vec[write_i++] = vec[i];
        }
    }
    vec.resize(write_i);
    vec.push_back(m);
}

struct Interval1D {
    uint32_t umask; // E-bit unit-edge mask on [1..G] (supports up to G <= 32!)
    int ep1, ep2;   // For anchored intervals: ep1 = anchor, ep2 = free endpoint; for free 1-seg: ep1 < ep2
};

struct AxisWitness {
    std::vector<int> z_act; // size n_anchors, 1-indexed in {1..G}
    std::vector<int> z_br;  // size NV (-1 if not an outside bridge on this axis)
    // line_ep[l][v] = pair(ep1, ep2) for vertex v on line l
    std::vector<std::vector<std::pair<int, int>>> line_ep;
};

// Exact 1D axis solver:
// Computes all bitwise-maximal (MA*MB)-bit cross-part overlap masks M achievable across `n_lines` active lines
// on grid {1..G} such that `(M & req_mask) == req_mask` AND every active line has >= 1 (A cap B) overlap!
// If `want_witness_for != nullptr`, stops as soon as `(M | *want_witness_for) == full_edges` and populates `out_wit`.
std::vector<uint32_t> solve_1d_axis(
    int G,
    int MA,
    int MB,
    int n_lines,
    int n_anchors,
    const std::vector<uint16_t>& h_masks, // size NV = MA + MB (bits in 0..n_lines-1)
    const std::vector<uint16_t>& v_masks, // size NV (bits in 0..n_anchors-1)
    uint32_t req_mask,
    uint32_t full_edges,
    const uint32_t* want_witness_for = nullptr,
    AxisWitness* out_wit = nullptr
) {
    int NV = MA + MB;
    std::vector<uint32_t> global_maximal;

    // Identify outside bridges on this axis: popcount(h_masks[v]) == 2 && popcount(v_masks[v]) == 0
    std::vector<int> br_verts;
    std::vector<std::pair<int, int>> br_span;
    for (int v = 0; v < NV; ++v) {
        if (__builtin_popcount(h_masks[v]) == 2 && v_masks[v] == 0) {
            int l1 = __builtin_ctz(h_masks[v]);
            int l2 = 31 - __builtin_clz(h_masks[v]);
            br_verts.push_back(v);
            br_span.push_back({l1, l2});
        }
    }
    int NBR = int(br_verts.size());

    // Precompute remaining future coverable edges after line l (`rem_poss[l]` = edges coverable on l+1..n_lines-1)
    std::vector<uint32_t> line_poss(n_lines, 0), rem_poss(n_lines, 0);
    for (int l = 0; l < n_lines; ++l) {
        for (int i = 0; i < MA; ++i) {
            if (!(h_masks[i] & (1u << l))) continue;
            for (int j = 0; j < MB; ++j) {
                if (h_masks[MA + j] & (1u << l)) {
                    line_poss[l] |= (1u << (i * MB + j));
                }
            }
        }
    }
    for (int l = n_lines - 2; l >= 0; --l) {
        rem_poss[l] = rem_poss[l + 1] | line_poss[l + 1];
    }

    // Active vertices per line l
    std::vector<std::vector<int>> line_A(n_lines), line_B(n_lines);
    for (int l = 0; l < n_lines; ++l) {
        for (int i = 0; i < MA; ++i) if (h_masks[i] & (1u << l)) line_A[l].push_back(i);
        for (int j = 0; j < MB; ++j) if (h_masks[MA + j] & (1u << l)) line_B[l].push_back(MA + j);
        // On a 1D line of length G-1 unit edges, we cannot place more than G-1 pairwise-disjoint non-empty intervals!
        if (int(line_A[l].size()) > G - 1 || int(line_B[l].size()) > G - 1) return {};
    }
    if (n_anchors > G) return {};

    std::vector<int> z_act(n_anchors, 0);
    std::vector<int> z_br(NV, -1);
    uint32_t used_z_act = 0;
    bool witness_done = false;

    auto eval_placement = [&]() {
        // Solve each line l = 0..n_lines-1 independently and fold maximal masks!
        std::vector<uint32_t> cur_masks = {0};
        // Only allocate witness tables when extracting a winning witness
        std::vector<std::vector<std::pair<uint32_t, std::vector<std::pair<int, int>>>>> wit_per_line;
        if (want_witness_for != nullptr) wit_per_line.resize(n_lines);

        for (int l = 0; l < n_lines; ++l) {
            const auto& LA = line_A[l];
            const auto& LB = line_B[l];
            int na = int(LA.size());
            int nb = int(LB.size());

            // Build 1D interval options for each participating vertex on line l
            auto build_opts = [&](int v) -> std::vector<Interval1D> {
                std::vector<Interval1D> opts;
                int pv = __builtin_popcount(v_masks[v]);
                int ph = __builtin_popcount(h_masks[v]);
                if (pv == 2) {
                    int c1 = __builtin_ctz(v_masks[v]);
                    int c2 = 31 - __builtin_clz(v_masks[v]);
                    int p1 = z_act[c1], p2 = z_act[c2];
                    uint32_t um = (1u << (p2 - 1)) - (1u << (p1 - 1));
                    opts.push_back({um, p1, p2});
                } else if (pv == 1 || (ph == 2 && pv == 0)) {
                    int p = (pv == 1) ? z_act[__builtin_ctz(v_masks[v])] : z_br[v];
                    for (int q = 1; q <= G; ++q) {
                        if (q == p) continue;
                        int lo = std::min(p, q), hi = std::max(p, q);
                        uint32_t um = (1u << (hi - 1)) - (1u << (lo - 1));
                        opts.push_back({um, p, q}); // ep1 = anchor p, ep2 = free endpoint q!
                    }
                } else {
                    // ph == 1 && pv == 0: free 1-segment interval [q1, q2]
                    for (int q1 = 1; q1 < G; ++q1) {
                        for (int q2 = q1 + 1; q2 <= G; ++q2) {
                            uint32_t um = (1u << (q2 - 1)) - (1u << (q1 - 1));
                            opts.push_back({um, q1, q2});
                        }
                    }
                }
                return opts;
            };

            std::vector<std::vector<Interval1D>> optsA(na), optsB(nb);
            for (int i = 0; i < na; ++i) {
                optsA[i] = build_opts(LA[i]);
                if (optsA[i].empty()) return;
            }
            for (int j = 0; j < nb; ++j) {
                optsB[j] = build_opts(LB[j]);
                if (optsB[j].empty()) return;
            }

            // Enumerate all pairwise-disjoint A tuples on line l
            struct PartTuple {
                uint32_t union_um;
                std::array<uint32_t, 6> um;
                std::array<std::pair<int, int>, 6> eps;
            };
            std::vector<PartTuple> tupA, tupB;
            PartTuple curT{};
            auto gen_part = [&](auto& self, int idx, int lim, const std::vector<std::vector<Interval1D>>& opts,
                                uint32_t used_um, std::vector<PartTuple>& out) -> void {
                if (idx == lim) {
                    curT.union_um = used_um;
                    out.push_back(curT);
                    return;
                }
                for (const auto& iv : opts[idx]) {
                    if ((iv.umask & used_um) != 0) continue;
                    curT.um[idx] = iv.umask;
                    curT.eps[idx] = {iv.ep1, iv.ep2};
                    self(self, idx + 1, lim, opts, used_um | iv.umask, out);
                }
            };
            gen_part(gen_part, 0, na, optsA, 0, tupA);
            if (tupA.empty()) return;
            gen_part(gen_part, 0, nb, optsB, 0, tupB);
            if (tupB.empty()) return;

            std::vector<uint32_t> line_max;
            for (const auto& ta : tupA) {
                for (const auto& tb : tupB) {
                    if ((ta.union_um & tb.union_um) == 0) continue; // active line MUST have >= 1 A cap B unit edge!
                    uint32_t em = 0;
                    for (int ia = 0; ia < na; ++ia) {
                        uint32_t ma = ta.um[ia];
                        int glob_a = LA[ia];
                        for (int jb = 0; jb < nb; ++jb) {
                            if ((ma & tb.um[jb]) != 0) {
                                int glob_b = LB[jb] - MA;
                                em |= (1u << (glob_a * MB + glob_b));
                            }
                        }
                    }
                    add_maximal_mask(line_max, em);
                    if (want_witness_for != nullptr) {
                        std::vector<std::pair<int, int>> ep_row(NV, {0, 0});
                        for (int ia = 0; ia < na; ++ia) ep_row[LA[ia]] = ta.eps[ia];
                        for (int jb = 0; jb < nb; ++jb) ep_row[LB[jb]] = tb.eps[jb];
                        wit_per_line[l].push_back({em, std::move(ep_row)});
                    }
                }
            }
            if (line_max.empty()) return;

            // Combine cur_masks x line_max with lookahead pruning against req_mask!
            std::vector<uint32_t> next_masks;
            uint32_t rem_p = rem_poss[l];
            for (uint32_t cm : cur_masks) {
                for (uint32_t lm : line_max) {
                    uint32_t nm = cm | lm;
                    if (((nm | rem_p) & req_mask) != req_mask) continue;
                    add_maximal_mask(next_masks, nm);
                }
            }
            if (next_masks.empty()) return;
            cur_masks = std::move(next_masks);
        }

        for (uint32_t m : cur_masks) {
            add_maximal_mask(global_maximal, m);
            if (want_witness_for != nullptr && !witness_done && ((m | *want_witness_for) == full_edges)) {
                // Reconstruct concrete per-line endpoints achieving a mask `acc` with `(acc | *want_witness_for) == full_edges`
                std::vector<std::vector<std::pair<int, int>>> chosen_eps(n_lines);
                auto pick_lines = [&](auto& self_p, int l, uint32_t acc) -> bool {
                    if (l == n_lines) return ((acc | *want_witness_for) == full_edges);
                    for (const auto& pr : wit_per_line[l]) {
                        if (((acc | pr.first | rem_poss[l]) & req_mask) != req_mask) continue;
                        chosen_eps[l] = pr.second;
                        if (self_p(self_p, l + 1, acc | pr.first)) return true;
                    }
                    return false;
                };
                if (pick_lines(pick_lines, 0, 0)) {
                    out_wit->z_act = z_act;
                    out_wit->z_br = z_br;
                    out_wit->line_ep = std::move(chosen_eps);
                    witness_done = true;
                    return;
                }
            }
        }
    };

    // Enumerate bridge coordinates z_br for br_verts[0..NBR-1] outside used_z_act
    auto enum_bridges = [&](auto& self_br, int bi) -> void {
        if (witness_done) return;
        if (bi == NBR) {
            eval_placement();
            return;
        }
        int v = br_verts[bi];
        for (int coord = 1; coord <= G; ++coord) {
            if (used_z_act & (1u << (coord - 1))) continue;
            bool conflict = false;
            for (int prev = 0; prev < bi; ++prev) {
                if (z_br[br_verts[prev]] == coord) {
                    if (std::max(br_span[prev].first, br_span[bi].first) <
                        std::min(br_span[prev].second, br_span[bi].second)) {
                        conflict = true;
                        break;
                    }
                }
            }
            if (conflict) continue;
            z_br[v] = coord;
            self_br(self_br, bi + 1);
            if (witness_done) return;
        }
    };

    // Enumerate strictly increasing active anchor coordinates 1 <= z_act[0] < ... < z_act[n_anchors-1] <= G
    auto enum_anchors = [&](auto& self_an, int ai, int min_val) -> void {
        if (witness_done) return;
        if (ai == n_anchors) {
            enum_bridges(enum_bridges, 0);
            return;
        }
        int max_val = G - (n_anchors - 1 - ai);
        for (int val = min_val; val <= max_val; ++val) {
            z_act[ai] = val;
            used_z_act |= (1u << (val - 1));
            self_an(self_an, ai + 1, val + 1);
            used_z_act &= ~(1u << (val - 1));
            if (witness_done) return;
        }
    };

    enum_anchors(enum_anchors, 0, 1);
    return global_maximal;
}

std::vector<Polyline> stitch_witness(
    int LH,
    int LV,
    int NV,
    const std::vector<uint16_t>& h_masks,
    const std::vector<uint16_t>& v_masks,
    const AxisWitness& wx, // X-axis: n_lines=LH, n_anchors=LV (z_act = col x-coords, line_ep[r][v] = x-endpoints)
    const AxisWitness& wy  // Y-axis: n_lines=LV, n_anchors=LH (z_act = row y-coords, line_ep[c][v] = y-endpoints)
) {
    (void)LH;
    (void)LV;
    std::vector<Polyline> out(NV);
    for (int v = 0; v < NV; ++v) {
        int ph = __builtin_popcount(h_masks[v]);
        int pv = __builtin_popcount(v_masks[v]);
        Polyline p{};
        if (ph == 2 && pv == 1) {
            int r1 = __builtin_ctz(h_masks[v]);
            int r2 = 31 - __builtin_clz(h_masks[v]);
            int c0 = __builtin_ctz(v_masks[v]);
            p.ori = 1;
            p.y0 = wy.z_act[r1];
            p.y2 = p.y4 = wy.z_act[r2];
            p.x1 = wx.z_act[c0];
            p.x0 = wx.line_ep[r1][v].second;
            p.x3 = wx.line_ep[r2][v].second;
        } else if (ph == 1 && pv == 2) {
            int r0 = __builtin_ctz(h_masks[v]);
            int c1 = __builtin_ctz(v_masks[v]);
            int c2 = 31 - __builtin_clz(v_masks[v]);
            p.ori = 0;
            p.x0 = p.x1 = wx.z_act[c1];
            p.x3 = wx.z_act[c2];
            p.y2 = wy.z_act[r0];
            p.y0 = wy.line_ep[c1][v].second;
            p.y4 = wy.line_ep[c2][v].second;
        } else if (ph == 1 && pv == 1) {
            int r0 = __builtin_ctz(h_masks[v]);
            int c0 = __builtin_ctz(v_masks[v]);
            p.ori = 1;
            p.y0 = wy.z_act[r0];
            p.x1 = p.x3 = wx.z_act[c0];
            p.x0 = wx.line_ep[r0][v].second;
            p.y2 = p.y4 = wy.line_ep[c0][v].second;
        } else if (ph == 1 && pv == 0) {
            int r0 = __builtin_ctz(h_masks[v]);
            p.ori = 1;
            p.y0 = p.y2 = p.y4 = wy.z_act[r0];
            p.x0 = wx.line_ep[r0][v].first;
            p.x1 = p.x3 = wx.line_ep[r0][v].second;
        } else if (ph == 0 && pv == 1) {
            int c0 = __builtin_ctz(v_masks[v]);
            p.ori = 1;
            p.x0 = p.x1 = p.x3 = wx.z_act[c0];
            p.y0 = wy.line_ep[c0][v].first;
            p.y2 = p.y4 = wy.line_ep[c0][v].second;
        } else if (ph == 2 && pv == 0) {
            int r1 = __builtin_ctz(h_masks[v]);
            int r2 = 31 - __builtin_clz(h_masks[v]);
            p.ori = 1;
            p.y0 = wy.z_act[r1];
            p.y2 = p.y4 = wy.z_act[r2];
            p.x1 = wx.z_br[v];
            p.x0 = wx.line_ep[r1][v].second;
            p.x3 = wx.line_ep[r2][v].second;
        } else if (ph == 0 && pv == 2) {
            int c1 = __builtin_ctz(v_masks[v]);
            int c2 = 31 - __builtin_clz(v_masks[v]);
            p.ori = 0;
            p.x0 = p.x1 = wx.z_act[c1];
            p.x3 = wx.z_act[c2];
            p.y2 = wy.z_br[v];
            p.y0 = wy.line_ep[c1][v].second;
            p.y4 = wy.line_ep[c2][v].second;
        } else {
            throw std::runtime_error("Unexpected (ph, pv) in stitch_witness!");
        }
        out[v] = p;
    }
    return out;
}

bool check_forest_assignment_fast(
    int LH, int LV, int MA, int MB,
    const std::vector<Sig>& sigs,
    const std::vector<int>& A,
    const std::vector<int>& B,
    const std::vector<int>& line_cap
) {
    int L = LH + LV;
    int NE = MA * MB;
    std::vector<uint16_t> allowed(NE, 0);
    for (int i = 0; i < MA; ++i) {
        const Sig& sa = sigs[A[i]];
        for (int j = 0; j < MB; ++j) {
            const Sig& sb = sigs[B[j]];
            uint16_t hm = sa.h_mask & sb.h_mask;
            uint16_t vm = sa.v_mask & sb.v_mask;
            if (sa.is_3vhv && sb.is_3vhv && sa.r_vhv == sb.r_vhv) {
                if (std::max(sa.c1_vhv, sb.c1_vhv) >= std::min(sa.c2_vhv, sb.c2_vhv)) hm &= ~(1u << sa.r_vhv);
            }
            if (sa.is_3hvh && sb.is_3hvh && sa.c_hvh == sb.c_hvh) {
                if (std::max(sa.r1_hvh, sb.r1_hvh) >= std::min(sa.r2_hvh, sb.r2_hvh)) vm &= ~(1u << sa.c_hvh);
            }
            uint16_t mask = hm | (vm << LH);
            if (mask == 0) return false;
            allowed[i * MB + j] = mask;
        }
    }
    std::vector<int> order(NE);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](int e1, int e2) {
        return __builtin_popcount(allowed[e1]) < __builtin_popcount(allowed[e2]);
    });

    std::vector<int> rem_cap = line_cap;
    int NV = MA + MB;
    std::vector<std::vector<uint8_t>> uf(L, std::vector<uint8_t>(NV));
    for (int l = 0; l < L; ++l) for (int v = 0; v < NV; ++v) uf[l][v] = uint8_t(v);
    auto find_root = [](const std::vector<uint8_t>& p, int x) {
        while (p[x] != x) x = p[x];
        return x;
    };

    auto dfs = [&](auto& self, int idx) -> bool {
        if (idx == NE) return true;
        int e = order[idx];
        int u = e / MB;
        int w = MA + (e % MB);
        uint16_t m = allowed[e];
        while (m) {
            int l = __builtin_ctz(m);
            m &= (m - 1);
            if (rem_cap[l] <= 0) continue;
            int ru = find_root(uf[l], u);
            int rw = find_root(uf[l], w);
            if (ru == rw) continue;
            uint8_t old_p = uf[l][ru];
            uf[l][ru] = uint8_t(rw);
            rem_cap[l]--;
            if (self(self, idx + 1)) return true;
            rem_cap[l]++;
            uf[l][ru] = old_p;
        }
        return false;
    };
    return dfs(dfs, 0);
}

int main(int argc, char** argv) {
    int MA = (argc >= 2) ? std::stoi(argv[1]) : 4;
    int MB = (argc >= 3) ? std::stoi(argv[2]) : 5;
    int G  = (argc >= 4) ? std::stoi(argv[3]) : 8;
    int num_threads = (argc >= 5) ? std::stoi(argv[4]) : int(std::thread::hardware_concurrency());
    if (num_threads < 1) num_threads = 4;

    auto t0 = std::chrono::steady_clock::now();
    int max_L = 3 * (MA + MB) - MA * MB;
    int E = G - 1;
    uint32_t full_edges = (1u << (MA * MB)) - 1;

    std::atomic<bool> found{false};
    std::mutex sol_mtx;
    std::vector<Polyline> win_A, win_B;
    int win_LH = 0, win_LV = 0;

    uint64_t grand_canon_skel = 0;
    uint64_t grand_forest_skel = 0;
    uint64_t grand_x_pass = 0;

    std::cout << "=== Factorized 1D Exact Decision: B_2-EPG K_{" << MA << "," << MB << "} on " << G << "x" << G
              << " (max_L=" << max_L << ", threads=" << num_threads << ") ===" << std::endl;

    // Iterate over all (LH >= LV >= 1) with LH <= G, LV <= G, LH + LV <= max_L
    // Put largest L (d=0, 1) or smallest? Let's run LH+LV descending so SAT positive controls hit immediately!
    std::vector<std::pair<int, int>> shapes;
    for (int L = std::min(2 * G, max_L); L >= 2; --L) {
        for (int lh = std::min(G, L - 1); lh >= (L + 1) / 2; --lh) {
            int lv = L - lh;
            if (lv >= 1 && lv <= G && lh <= 2 * MA && lv <= 2 * MA && lh <= 2 * MB && lv <= 2 * MB) {
                shapes.push_back({lh, lv});
            }
        }
    }

    for (auto [LH, LV] : shapes) {
        if (found.load()) break;
        auto sh_t0 = std::chrono::steady_clock::now();
        int max_def = max_L - (LH + LV);

        std::vector<Sig> sigs;
        for (uint16_t hm = 0; hm < (1u << LH); ++hm) {
            int ph = __builtin_popcount(hm);
            if (ph > 2) continue;
            for (uint16_t vm = 0; vm < (1u << LV); ++vm) {
                int pv = __builtin_popcount(vm);
                if (pv > 2) continue;
                int tot = ph + pv;
                if (tot < 1 || tot > 3) continue;
                int d = 3 - tot;
                if (d > max_def) continue;
                Sig s{};
                s.h_mask = hm;
                s.v_mask = vm;
                s.cnt = uint8_t(tot);
                s.def = uint8_t(d);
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
        if (NS == 0) continue;

        std::vector<std::vector<uint8_t>> compat_same(NS, std::vector<uint8_t>(NS, 1));
        for (int i = 0; i < NS; ++i) {
            for (int j = 0; j < NS; ++j) {
                const Sig& a = sigs[i];
                const Sig& b = sigs[j];
                if (a.is_3vhv && b.is_3vhv && a.r_vhv == b.r_vhv) {
                    if (std::max(a.c1_vhv, b.c1_vhv) < std::min(a.c2_vhv, b.c2_vhv)) compat_same[i][j] = 0;
                }
                if (a.is_3hvh && b.is_3hvh && a.c_hvh == b.c_hvh) {
                    if (std::max(a.r1_hvh, b.r1_hvh) < std::min(a.r2_hvh, b.r2_hvh)) compat_same[i][j] = 0;
                }
            }
        }

        auto find_sig_idx = [&](uint16_t hm, uint16_t vm) -> int {
            for (int i = 0; i < NS; ++i) if (sigs[i].h_mask == hm && sigs[i].v_mask == vm) return i;
            return -1;
        };
        std::vector<std::vector<int>> sym_maps;
        for (int rev_r = 0; rev_r < 2; ++rev_r) {
            for (int rev_c = 0; rev_c < 2; ++rev_c) {
                for (int tr = 0; tr < (LH == LV ? 2 : 1); ++tr) {
                    if (rev_r == 0 && rev_c == 0 && tr == 0) continue;
                    std::vector<int> mp(NS);
                    for (int i = 0; i < NS; ++i) {
                        uint16_t hm = sigs[i].h_mask, vm = sigs[i].v_mask;
                        uint16_t nh = 0, nv = 0;
                        for (int r = 0; r < LH; ++r) if (hm & (1u << r)) nh |= (1u << (rev_r ? (LH - 1 - r) : r));
                        for (int c = 0; c < LV; ++c) if (vm & (1u << c)) nv |= (1u << (rev_c ? (LV - 1 - c) : c));
                        if (tr) std::swap(nh, nv);
                        mp[i] = find_sig_idx(nh, nv);
                    }
                    sym_maps.push_back(std::move(mp));
                }
            }
        }

        uint16_t all_h = (1u << LH) - 1;
        uint16_t all_v = (1u << LV) - 1;

        // Pre-generate all valid A-tuples (size MA) so all 20 threads parallelize cleanly over A-tuples!
        std::vector<std::vector<int>> all_A_tuples;
        std::vector<int> curA(MA);
        auto genA = [&](auto& selfA, int depth, int start_i, int d_sum, uint16_t hm_u, uint16_t vm_u) -> void {
            if (depth == MA) {
                if (hm_u != all_h || vm_u != all_v) return;
                // Check line count <= G - 1 on every row and col!
                for (int r = 0; r < LH; ++r) {
                    int cnt = 0;
                    for (int x : curA) if (sigs[x].h_mask & (1u << r)) cnt++;
                    if (cnt > E) return;
                }
                for (int c = 0; c < LV; ++c) {
                    int cnt = 0;
                    for (int x : curA) if (sigs[x].v_mask & (1u << c)) cnt++;
                    if (cnt > E) return;
                }
                all_A_tuples.push_back(curA);
                return;
            }
            for (int i = start_i; i < NS; ++i) {
                if (d_sum + sigs[i].def > max_def) continue;
                bool ok = true;
                for (int prev = 0; prev < depth; ++prev) {
                    if (!compat_same[curA[prev]][i]) { ok = false; break; }
                }
                if (!ok) continue;
                curA[depth] = i;
                selfA(selfA, depth + 1, i, d_sum + sigs[i].def, hm_u | sigs[i].h_mask, vm_u | sigs[i].v_mask);
            }
        };
        genA(genA, 0, 0, 0, 0, 0);

        std::atomic<size_t> next_a{0};
        std::atomic<uint64_t> sh_canon{0}, sh_forest{0}, sh_xpass{0};

        auto worker = [&]() {
            std::vector<int> B(MB);
            while (!found.load(std::memory_order_relaxed)) {
                size_t aid = next_a.fetch_add(1, std::memory_order_relaxed);
                if (aid >= all_A_tuples.size()) break;
                const auto& A = all_A_tuples[aid];

                int dA = 0;
                std::vector<int> a_cnt(LH + LV, 0);
                for (int x : A) {
                    dA += sigs[x].def;
                    for (int r = 0; r < LH; ++r) if (sigs[x].h_mask & (1u << r)) a_cnt[r]++;
                    for (int c = 0; c < LV; ++c) if (sigs[x].v_mask & (1u << c)) a_cnt[LH + c]++;
                }
                int rem_def = max_def - dA;

                // Quick symmetry pre-check on A alone: if some sym maps A to As < A, ANY B paired with A maps to < (A, B)!
                bool a_can_be_canon = true;
                std::vector<int> stab_syms;
                for (size_t si = 0; si < sym_maps.size(); ++si) {
                    const auto& mp = sym_maps[si];
                    std::vector<int> As(MA);
                    for (int k = 0; k < MA; ++k) As[k] = mp[A[k]];
                    std::sort(As.begin(), As.end());
                    if (As < A) { a_can_be_canon = false; break; }
                    if (As == A) stab_syms.push_back(int(si));
                }
                if (!a_can_be_canon) continue;

                // Eligible B signatures
                std::vector<int> b_cand;
                for (int j = 0; j < NS; ++j) {
                    if (sigs[j].def > rem_def) continue;
                    bool hits_all = true;
                    for (int k = 0; k < MA; ++k) {
                        if (((sigs[j].h_mask & sigs[A[k]].h_mask) == 0) &&
                            ((sigs[j].v_mask & sigs[A[k]].v_mask) == 0)) {
                            hits_all = false;
                            break;
                        }
                    }
                    if (hits_all) b_cand.push_back(j);
                }
                int NBC = int(b_cand.size());
                if (NBC == 0) continue;

                uint64_t loc_canon = 0, loc_forest = 0, loc_xpass = 0;

                auto genB = [&](auto& selfB, int depthB, int start_q, int db_sum, uint16_t bhm, uint16_t bvm) -> void {
                    if (found.load(std::memory_order_relaxed)) return;
                    if (depthB == MB) {
                        if (bhm != all_h || bvm != all_v) return;
                        std::vector<int> lcap(LH + LV, 0);
                        int cap_sum = 0;
                        for (int r = 0; r < LH; ++r) {
                            int bc = 0;
                            for (int k = 0; k < MB; ++k) if (sigs[B[k]].h_mask & (1u << r)) bc++;
                            if (bc > E) return;
                            lcap[r] = std::min({E, a_cnt[r] + bc - 1, a_cnt[r] * bc});
                            cap_sum += lcap[r];
                        }
                        for (int c = 0; c < LV; ++c) {
                            int bc = 0;
                            for (int k = 0; k < MB; ++k) if (sigs[B[k]].v_mask & (1u << c)) bc++;
                            if (bc > E) return;
                            lcap[LH + c] = std::min({E, a_cnt[LH + c] + bc - 1, a_cnt[LH + c] * bc});
                            cap_sum += lcap[LH + c];
                        }
                        if (cap_sum < MA * MB) return;

                        for (int si : stab_syms) {
                            const auto& mp = sym_maps[si];
                            std::vector<int> Bs(MB);
                            for (int k = 0; k < MB; ++k) Bs[k] = mp[B[k]];
                            std::sort(Bs.begin(), Bs.end());
                            if (Bs < B) return;
                        }
                        loc_canon++;

                        if (!check_forest_assignment_fast(LH, LV, MA, MB, sigs, A, B, lcap)) return;
                        loc_forest++;

                        // Build h_masks, v_masks for NV = MA + MB vertices
                        int NV = MA + MB;
                        std::vector<uint16_t> hm(NV), vm(NV);
                        for (int i = 0; i < MA; ++i) { hm[i] = sigs[A[i]].h_mask; vm[i] = sigs[A[i]].v_mask; }
                        for (int j = 0; j < MB; ++j) { hm[MA + j] = sigs[B[j]].h_mask; vm[MA + j] = sigs[B[j]].v_mask; }

                        // Check inactive-line budgets before 1D search!
                        int br_x_cnt = 0, br_y_cnt = 0;
                        for (int v = 0; v < NV; ++v) {
                            if (__builtin_popcount(hm[v]) == 2 && vm[v] == 0) br_x_cnt++;
                            if (hm[v] == 0 && __builtin_popcount(vm[v]) == 2) br_y_cnt++;
                        }
                        if (br_x_cnt > 0 && LV >= G) return; // need >= 1 inactive col!
                        if (br_y_cnt > 0 && LH >= G) return; // need >= 1 inactive row!

                        uint32_t poss_X = 0, poss_Y = 0;
                        for (int i = 0; i < MA; ++i) {
                            for (int j = 0; j < MB; ++j) {
                                if (hm[i] & hm[MA + j]) poss_X |= (1u << (i * MB + j));
                                if (vm[i] & vm[MA + j]) poss_Y |= (1u << (i * MB + j));
                            }
                        }
                        if ((poss_X | poss_Y) != full_edges) return;
                        uint32_t req_X = full_edges & ~poss_Y;

                        auto masks_X = solve_1d_axis(G, MA, MB, LH, LV, hm, vm, req_X, full_edges);
                        if (masks_X.empty()) return;
                        loc_xpass++;

                        uint32_t union_X = 0;
                        for (uint32_t mx : masks_X) union_X |= mx;
                        uint32_t req_Y = full_edges & ~union_X;

                        auto masks_Y = solve_1d_axis(G, MA, MB, LV, LH, vm, hm, req_Y, full_edges);
                        if (masks_Y.empty()) return;

                        for (uint32_t mx : masks_X) {
                            for (uint32_t my : masks_Y) {
                                if ((mx | my) == full_edges) {
                                    // EXTRACT EXACT 2D WITNESS AND VERIFY!
                                    AxisWitness wx, wy;
                                    uint32_t target_for_X = my;
                                    solve_1d_axis(G, MA, MB, LH, LV, hm, vm, req_X, full_edges, &target_for_X, &wx);
                                    uint32_t target_for_Y = mx;
                                    solve_1d_axis(G, MA, MB, LV, LH, vm, hm, req_Y, full_edges, &target_for_Y, &wy);
                                    auto polys = stitch_witness(LH, LV, NV, hm, vm, wx, wy);
                                    std::vector<Polyline> cA(polys.begin(), polys.begin() + MA);
                                    std::vector<Polyline> cB(polys.begin() + MA, polys.end());
                                    if (!verify_witness_exact(G, MA, MB, cA, cB)) {
                                        throw std::runtime_error("INTERNAL ERROR: Factorized witness failed exact 112-bit verification!");
                                    }
                                    std::lock_guard<std::mutex> lk(sol_mtx);
                                    if (!found.load()) {
                                        found.store(true);
                                        win_LH = LH;
                                        win_LV = LV;
                                        win_A = std::move(cA);
                                        win_B = std::move(cB);
                                    }
                                    return;
                                }
                            }
                        }
                        return;
                    }

                    for (int q = start_q; q < NBC; ++q) {
                        int bj = b_cand[q];
                        if (db_sum + sigs[bj].def > rem_def) continue;
                        bool ok = true;
                        for (int prev = 0; prev < depthB; ++prev) {
                            if (!compat_same[B[prev]][bj]) { ok = false; break; }
                        }
                        if (!ok) continue;
                        B[depthB] = bj;
                        selfB(selfB, depthB + 1, q, db_sum + sigs[bj].def, bhm | sigs[bj].h_mask, bvm | sigs[bj].v_mask);
                        if (found.load(std::memory_order_relaxed)) return;
                    }
                };

                genB(genB, 0, 0, 0, 0, 0);
                sh_canon.fetch_add(loc_canon, std::memory_order_relaxed);
                sh_forest.fetch_add(loc_forest, std::memory_order_relaxed);
                sh_xpass.fetch_add(loc_xpass, std::memory_order_relaxed);
            }
        };

        std::vector<std::thread> pool;
        for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker);
        for (auto& th : pool) th.join();

        double sh_dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - sh_t0).count();
        grand_canon_skel += sh_canon.load();
        grand_forest_skel += sh_forest.load();
        grand_x_pass += sh_xpass.load();

        std::cout << "  shape (" << LH << "," << LV << ")[d=" << max_def << "]:"
                  << " A_tuples=" << all_A_tuples.size()
                  << " canon_skel=" << sh_canon.load()
                  << " forest_skel=" << sh_forest.load()
                  << " X_realizable=" << sh_xpass.load()
                  << " time=" << std::fixed << std::setprecision(3) << sh_dt << "s" << std::endl;
    }

    double tot_dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (found.load()) {
        std::cout << "RESULT: SAT (FEASIBLE!) in " << std::fixed << std::setprecision(3) << tot_dt << "s"
                  << " | winning_shape=(" << win_LH << "," << win_LV << ")\n";
        for (size_t i = 0; i < win_A.size(); ++i) {
            auto p = win_A[i];
            std::cout << "A[" << i << "]: ori=" << p.ori
                      << " x=(" << p.x0 << "," << p.x1 << "," << p.x3 << ")"
                      << " y=(" << p.y0 << "," << p.y2 << "," << p.y4 << ")\n";
        }
        for (size_t j = 0; j < win_B.size(); ++j) {
            auto p = win_B[j];
            std::cout << "B[" << j << "]: ori=" << p.ori
                      << " x=(" << p.x0 << "," << p.x1 << "," << p.x3 << ")"
                      << " y=(" << p.y0 << "," << p.y2 << "," << p.y4 << ")\n";
        }
    } else {
        std::cout << "RESULT: UNSAT (EXHAUSTIVELY PROVEN INFEASIBLE!) in " << std::fixed << std::setprecision(3) << tot_dt << "s"
                  << " | total_canon_skel=" << grand_canon_skel
                  << " | total_forest_skel=" << grand_forest_skel
                  << " | total_X_realizable=" << grand_x_pass << "\n";
    }
    return 0;
}
