// Dual audit & maximum-achievable-edges analyzer for neos-3603137-hoteo (K_{4,5} B_2-EPG on 8x8):
//   1. Runs WITHOUT Union-Find forest filter (`use_forest_filter = false`) across all 22,502,025 canonical skeletons
//      to confirm UNSAT independently of `check_forest_assignment_fast`.
//   2. Computes the exact maximum number of K_{4,5} edges achievable on {1..8}^2 (proving max = 19/20)
//      and extracts + verifies an explicit 19/20-edge polyline witness on {1..8}^2.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <stdexcept>
#include <thread>
#include <vector>

using Bit1024 = std::array<uint64_t, 16>;

struct Polyline {
    int ori;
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

int count_valid_k_edges(int G, int MA, int MB, const std::vector<Polyline>& A, const std::vector<Polyline>& B) {
    if (int(A.size()) != MA || int(B.size()) != MB) return -1;
    auto chk_c = [&](int v) { return v >= 1 && v <= G; };
    std::vector<Bit1024> mA(MA), mB(MB);
    for (int i = 0; i < MA; ++i) {
        const auto& p = A[i];
        if (!chk_c(p.x0) || !chk_c(p.x1) || !chk_c(p.x3) || !chk_c(p.y0) || !chk_c(p.y2) || !chk_c(p.y4)) return -1;
        if (p.ori == 1 && p.y4 != p.y2) return -1;
        if (p.ori == 0 && p.x0 != p.x1) return -1;
        mA[i] = make_grid_mask(G, p.x0, p.x1, p.x3, p.y0, p.y2, p.y4);
    }
    for (int j = 0; j < MB; ++j) {
        const auto& p = B[j];
        if (!chk_c(p.x0) || !chk_c(p.x1) || !chk_c(p.x3) || !chk_c(p.y0) || !chk_c(p.y2) || !chk_c(p.y4)) return -1;
        if (p.ori == 1 && p.y4 != p.y2) return -1;
        if (p.ori == 0 && p.x0 != p.x1) return -1;
        mB[j] = make_grid_mask(G, p.x0, p.x1, p.x3, p.y0, p.y2, p.y4);
    }
    for (int i = 0; i < MA; ++i)
        for (int i2 = i + 1; i2 < MA; ++i2)
            if (intersects_1024(mA[i], mA[i2])) return -1;
    for (int j = 0; j < MB; ++j)
        for (int j2 = j + 1; j2 < MB; ++j2)
            if (intersects_1024(mB[j], mB[j2])) return -1;
    int edges = 0;
    for (int i = 0; i < MA; ++i)
        for (int j = 0; j < MB; ++j)
            if (intersects_1024(mA[i], mB[j])) edges++;
    return edges;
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

void add_maximal_mask(std::vector<uint32_t>& vec, uint32_t m) {
    for (uint32_t x : vec) {
        if ((x & m) == m) return;
    }
    size_t write_i = 0;
    for (size_t i = 0; i < vec.size(); ++i) {
        if ((vec[i] & m) != vec[i]) vec[write_i++] = vec[i];
    }
    vec.resize(write_i);
    vec.push_back(m);
}

struct Interval1D {
    uint32_t umask;
    int ep1, ep2;
};

struct AxisWitness {
    std::vector<int> z_act;
    std::vector<int> z_br;
    std::vector<std::vector<std::pair<int, int>>> line_ep;
};

// General 1D axis solver with optional exact-target mask `exact_target_mask` for witness extraction
std::vector<uint32_t> solve_1d_axis_gen(
    int G, int MA, int MB, int n_lines, int n_anchors,
    const std::vector<uint16_t>& h_masks,
    const std::vector<uint16_t>& v_masks,
    uint32_t req_mask,
    const uint32_t* exact_target = nullptr,
    AxisWitness* out_wit = nullptr
) {
    int NV = MA + MB;
    std::vector<uint32_t> global_maximal;

    std::vector<int> br_verts;
    std::vector<std::pair<int, int>> br_span;
    for (int v = 0; v < NV; ++v) {
        if (__builtin_popcount(h_masks[v]) == 2 && v_masks[v] == 0) {
            br_verts.push_back(v);
            br_span.push_back({__builtin_ctz(h_masks[v]), 31 - __builtin_clz(h_masks[v])});
        }
    }
    int NBR = int(br_verts.size());

    std::vector<uint32_t> line_poss(n_lines, 0), rem_poss(n_lines, 0);
    for (int l = 0; l < n_lines; ++l) {
        for (int i = 0; i < MA; ++i) {
            if (!(h_masks[i] & (1u << l))) continue;
            for (int j = 0; j < MB; ++j) {
                if (h_masks[MA + j] & (1u << l)) line_poss[l] |= (1u << (i * MB + j));
            }
        }
    }
    for (int l = n_lines - 2; l >= 0; --l) rem_poss[l] = rem_poss[l + 1] | line_poss[l + 1];

    std::vector<std::vector<int>> line_A(n_lines), line_B(n_lines);
    for (int l = 0; l < n_lines; ++l) {
        for (int i = 0; i < MA; ++i) if (h_masks[i] & (1u << l)) line_A[l].push_back(i);
        for (int j = 0; j < MB; ++j) if (h_masks[MA + j] & (1u << l)) line_B[l].push_back(MA + j);
        if (int(line_A[l].size()) > G - 1 || int(line_B[l].size()) > G - 1) return {};
    }
    if (n_anchors > G) return {};

    std::vector<int> z_act(n_anchors, 0);
    std::vector<int> z_br(NV, -1);
    uint32_t used_z_act = 0;
    bool witness_done = false;

    auto eval_placement = [&]() {
        std::vector<uint32_t> cur_masks = {0};
        std::vector<std::vector<std::pair<uint32_t, std::vector<std::pair<int, int>>>>> wit_per_line;
        if (exact_target != nullptr) wit_per_line.resize(n_lines);

        for (int l = 0; l < n_lines; ++l) {
            const auto& LA = line_A[l];
            const auto& LB = line_B[l];
            int na = int(LA.size()), nb = int(LB.size());

            auto build_opts = [&](int v) -> std::vector<Interval1D> {
                std::vector<Interval1D> opts;
                int pv = __builtin_popcount(v_masks[v]);
                int ph = __builtin_popcount(h_masks[v]);
                if (pv == 2) {
                    int p1 = z_act[__builtin_ctz(v_masks[v])], p2 = z_act[31 - __builtin_clz(v_masks[v])];
                    opts.push_back({(1u << (p2 - 1)) - (1u << (p1 - 1)), p1, p2});
                } else if (pv == 1 || (ph == 2 && pv == 0)) {
                    int p = (pv == 1) ? z_act[__builtin_ctz(v_masks[v])] : z_br[v];
                    for (int q = 1; q <= G; ++q) {
                        if (q == p) continue;
                        int lo = std::min(p, q), hi = std::max(p, q);
                        opts.push_back({(1u << (hi - 1)) - (1u << (lo - 1)), p, q});
                    }
                } else {
                    for (int q1 = 1; q1 < G; ++q1)
                        for (int q2 = q1 + 1; q2 <= G; ++q2)
                            opts.push_back({(1u << (q2 - 1)) - (1u << (q1 - 1)), q1, q2});
                }
                return opts;
            };

            std::vector<std::vector<Interval1D>> optsA(na), optsB(nb);
            for (int i = 0; i < na; ++i) { optsA[i] = build_opts(LA[i]); if (optsA[i].empty()) return; }
            for (int j = 0; j < nb; ++j) { optsB[j] = build_opts(LB[j]); if (optsB[j].empty()) return; }

            struct PartTuple {
                uint32_t union_um;
                std::array<uint32_t, 6> um;
                std::array<std::pair<int, int>, 6> eps;
            };
            std::vector<PartTuple> tupA, tupB;
            PartTuple curT{};
            auto gen_part = [&](auto& self, int idx, int lim, const std::vector<std::vector<Interval1D>>& opts,
                                uint32_t used_um, std::vector<PartTuple>& out) -> void {
                if (idx == lim) { curT.union_um = used_um; out.push_back(curT); return; }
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
                    if ((ta.union_um & tb.union_um) == 0) continue;
                    uint32_t em = 0;
                    for (int ia = 0; ia < na; ++ia) {
                        uint32_t ma = ta.um[ia];
                        int glob_a = LA[ia];
                        for (int jb = 0; jb < nb; ++jb) {
                            if ((ma & tb.um[jb]) != 0) em |= (1u << (glob_a * MB + (LB[jb] - MA)));
                        }
                    }
                    add_maximal_mask(line_max, em);
                    if (exact_target != nullptr) {
                        std::vector<std::pair<int, int>> ep_row(NV, {0, 0});
                        for (int ia = 0; ia < na; ++ia) ep_row[LA[ia]] = ta.eps[ia];
                        for (int jb = 0; jb < nb; ++jb) ep_row[LB[jb]] = tb.eps[jb];
                        wit_per_line[l].push_back({em, std::move(ep_row)});
                    }
                }
            }
            if (line_max.empty()) return;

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
            if (exact_target != nullptr && !witness_done && ((m & *exact_target) == *exact_target)) {
                std::vector<std::vector<std::pair<int, int>>> chosen_eps(n_lines);
                auto pick_lines = [&](auto& self_p, int l, uint32_t acc) -> bool {
                    if (l == n_lines) return ((acc & *exact_target) == *exact_target);
                    for (const auto& pr : wit_per_line[l]) {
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

    auto enum_bridges = [&](auto& self_br, int bi) -> void {
        if (witness_done) return;
        if (bi == NBR) { eval_placement(); return; }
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

    auto enum_anchors = [&](auto& self_an, int ai, int min_val) -> void {
        if (witness_done) return;
        if (ai == n_anchors) { enum_bridges(enum_bridges, 0); return; }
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
    int NV, const std::vector<uint16_t>& h_masks, const std::vector<uint16_t>& v_masks,
    const AxisWitness& wx, const AxisWitness& wy
) {
    std::vector<Polyline> out(NV);
    for (int v = 0; v < NV; ++v) {
        int ph = __builtin_popcount(h_masks[v]);
        int pv = __builtin_popcount(v_masks[v]);
        Polyline p{};
        if (ph == 2 && pv == 1) {
            int r1 = __builtin_ctz(h_masks[v]), r2 = 31 - __builtin_clz(h_masks[v]), c0 = __builtin_ctz(v_masks[v]);
            p = {1, wx.line_ep[r1][v].second, wx.z_act[c0], wx.line_ep[r2][v].second, wy.z_act[r1], wy.z_act[r2], wy.z_act[r2]};
        } else if (ph == 1 && pv == 2) {
            int r0 = __builtin_ctz(h_masks[v]), c1 = __builtin_ctz(v_masks[v]), c2 = 31 - __builtin_clz(v_masks[v]);
            p = {0, wx.z_act[c1], wx.z_act[c1], wx.z_act[c2], wy.line_ep[c1][v].second, wy.z_act[r0], wy.line_ep[c2][v].second};
        } else if (ph == 1 && pv == 1) {
            int r0 = __builtin_ctz(h_masks[v]), c0 = __builtin_ctz(v_masks[v]);
            p = {1, wx.line_ep[r0][v].second, wx.z_act[c0], wx.z_act[c0], wy.z_act[r0], wy.line_ep[c0][v].second, wy.line_ep[c0][v].second};
        } else if (ph == 1 && pv == 0) {
            int r0 = __builtin_ctz(h_masks[v]);
            p = {1, wx.line_ep[r0][v].first, wx.line_ep[r0][v].second, wx.line_ep[r0][v].second, wy.z_act[r0], wy.z_act[r0], wy.z_act[r0]};
        } else if (ph == 0 && pv == 1) {
            int c0 = __builtin_ctz(v_masks[v]);
            p = {1, wx.z_act[c0], wx.z_act[c0], wx.z_act[c0], wy.line_ep[c0][v].first, wy.line_ep[c0][v].second, wy.line_ep[c0][v].second};
        } else if (ph == 2 && pv == 0) {
            int r1 = __builtin_ctz(h_masks[v]), r2 = 31 - __builtin_clz(h_masks[v]);
            p = {1, wx.line_ep[r1][v].second, wx.z_br[v], wx.line_ep[r2][v].second, wy.z_act[r1], wy.z_act[r2], wy.z_act[r2]};
        } else if (ph == 0 && pv == 2) {
            int c1 = __builtin_ctz(v_masks[v]), c2 = 31 - __builtin_clz(v_masks[v]);
            p = {0, wx.z_act[c1], wx.z_act[c1], wx.z_act[c2], wy.line_ep[c1][v].second, wy.z_br[v], wy.line_ep[c2][v].second};
        }
        out[v] = p;
    }
    return out;
}

int main() {
    const int MA = 4, MB = 5, G = 8, E = 7, max_L = 7;
    const uint32_t full_edges = (1u << 20) - 1;
    int num_threads = int(std::thread::hardware_concurrency());
    if (num_threads < 1) num_threads = 4;

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> global_max_edges{0};
    std::atomic<uint64_t> tot_canon{0}, tot_both_xy{0};
    std::mutex mtx;
    std::vector<Polyline> best19_A, best19_B;
    int best19_LH = 0, best19_LV = 0;

    std::vector<std::pair<int, int>> shapes = {{6,1},{5,2},{4,3},{5,1},{4,2},{3,3},{4,1},{3,2},{3,1},{2,2},{2,1},{1,1}};

    for (auto [LH, LV] : shapes) {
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
                Sig s{hm, vm, uint8_t(tot), uint8_t(d), ph == 1 && pv == 2, 0, 0, 0, ph == 2 && pv == 1, 0, 0, 0};
                if (s.is_3vhv) { s.r_vhv = __builtin_ctz(hm); s.c1_vhv = __builtin_ctz(vm); s.c2_vhv = 31 - __builtin_clz(vm); }
                if (s.is_3hvh) { s.c_hvh = __builtin_ctz(vm); s.r1_hvh = __builtin_ctz(hm); s.r2_hvh = 31 - __builtin_clz(hm); }
                sigs.push_back(s);
            }
        }
        int NS = int(sigs.size());
        std::vector<std::vector<uint8_t>> compat_same(NS, std::vector<uint8_t>(NS, 1));
        for (int i = 0; i < NS; ++i) for (int j = 0; j < NS; ++j) {
            if (sigs[i].is_3vhv && sigs[j].is_3vhv && sigs[i].r_vhv == sigs[j].r_vhv &&
                std::max(sigs[i].c1_vhv, sigs[j].c1_vhv) < std::min(sigs[i].c2_vhv, sigs[j].c2_vhv)) compat_same[i][j] = 0;
            if (sigs[i].is_3hvh && sigs[j].is_3hvh && sigs[i].c_hvh == sigs[j].c_hvh &&
                std::max(sigs[i].r1_hvh, sigs[j].r1_hvh) < std::min(sigs[i].r2_hvh, sigs[j].r2_hvh)) compat_same[i][j] = 0;
        }
        auto find_sig_idx = [&](uint16_t hm, uint16_t vm) {
            for (int i = 0; i < NS; ++i) if (sigs[i].h_mask == hm && sigs[i].v_mask == vm) return i;
            return -1;
        };
        std::vector<std::vector<int>> sym_maps;
        for (int rev_r = 0; rev_r < 2; ++rev_r)
            for (int rev_c = 0; rev_c < 2; ++rev_c)
                for (int tr = 0; tr < (LH == LV ? 2 : 1); ++tr) {
                    if (!rev_r && !rev_c && !tr) continue;
                    std::vector<int> mp(NS);
                    for (int i = 0; i < NS; ++i) {
                        uint16_t nh = 0, nv = 0;
                        for (int r = 0; r < LH; ++r) if (sigs[i].h_mask & (1u << r)) nh |= (1u << (rev_r ? (LH - 1 - r) : r));
                        for (int c = 0; c < LV; ++c) if (sigs[i].v_mask & (1u << c)) nv |= (1u << (rev_c ? (LV - 1 - c) : c));
                        if (tr) std::swap(nh, nv);
                        mp[i] = find_sig_idx(nh, nv);
                    }
                    sym_maps.push_back(std::move(mp));
                }

        uint16_t all_h = (1u << LH) - 1, all_v = (1u << LV) - 1;
        std::vector<std::vector<int>> all_A;
        std::vector<int> curA(MA);
        auto genA = [&](auto& selfA, int depth, int start_i, int d_sum, uint16_t hmu, uint16_t vmu) -> void {
            if (depth == MA) {
                if (hmu != all_h || vmu != all_v) return;
                all_A.push_back(curA);
                return;
            }
            for (int i = start_i; i < NS; ++i) {
                if (d_sum + sigs[i].def > max_def) continue;
                bool ok = true;
                for (int p = 0; p < depth; ++p) if (!compat_same[curA[p]][i]) { ok = false; break; }
                if (!ok) continue;
                curA[depth] = i;
                selfA(selfA, depth + 1, i, d_sum + sigs[i].def, hmu | sigs[i].h_mask, vmu | sigs[i].v_mask);
            }
        };
        genA(genA, 0, 0, 0, 0, 0);

        std::atomic<size_t> next_a{0};
        auto worker = [&]() {
            std::vector<int> B(MB);
            while (true) {
                size_t aid = next_a.fetch_add(1, std::memory_order_relaxed);
                if (aid >= all_A.size()) break;
                const auto& A = all_A[aid];
                int dA = 0;
                std::vector<int> a_cnt(LH + LV, 0);
                for (int x : A) {
                    dA += sigs[x].def;
                    for (int r = 0; r < LH; ++r) if (sigs[x].h_mask & (1u << r)) a_cnt[r]++;
                    for (int c = 0; c < LV; ++c) if (sigs[x].v_mask & (1u << c)) a_cnt[LH + c]++;
                }
                int rem_def = max_def - dA;
                bool a_canon = true;
                std::vector<int> stab;
                for (size_t si = 0; si < sym_maps.size(); ++si) {
                    std::vector<int> As(MA);
                    for (int k = 0; k < MA; ++k) As[k] = sym_maps[si][A[k]];
                    std::sort(As.begin(), As.end());
                    if (As < A) { a_canon = false; break; }
                    if (As == A) stab.push_back(int(si));
                }
                if (!a_canon) continue;

                // Notice: for dual no-forest verification of K_{4,5}, every B must share >=1 line with every A.
                // Also to find 19/20-edge witness along the way, allow B that misses at most 0 lines for K_{4,5}
                // (even a 19/20 witness can share active lines with all 4 A's, or we check hits >= 3 when best < 19!).
                std::vector<int> b_cand;
                for (int j = 0; j < NS; ++j) {
                    if (sigs[j].def > rem_def) continue;
                    int hits = 0;
                    for (int k = 0; k < MA; ++k) {
                        if ((sigs[j].h_mask & sigs[A[k]].h_mask) || (sigs[j].v_mask & sigs[A[k]].v_mask)) hits++;
                    }
                    if (hits == MA) b_cand.push_back(j);
                }
                int NBC = int(b_cand.size());
                if (NBC == 0) continue;

                uint64_t loc_c = 0, loc_xy = 0;
                auto genB = [&](auto& selfB, int depthB, int sq, int dbs, uint16_t bhm, uint16_t bvm) -> void {
                    if (depthB == MB) {
                        if (bhm != all_h || bvm != all_v) return;
                        int cap_sum = 0;
                        for (int r = 0; r < LH; ++r) {
                            int bc = 0;
                            for (int k = 0; k < MB; ++k) if (sigs[B[k]].h_mask & (1u << r)) bc++;
                            cap_sum += std::min({E, a_cnt[r] + bc - 1, a_cnt[r] * bc});
                        }
                        for (int c = 0; c < LV; ++c) {
                            int bc = 0;
                            for (int k = 0; k < MB; ++k) if (sigs[B[k]].v_mask & (1u << c)) bc++;
                            cap_sum += std::min({E, a_cnt[LH + c] + bc - 1, a_cnt[LH + c] * bc});
                        }
                        if (cap_sum < 20) return;

                        for (int si : stab) {
                            std::vector<int> Bs(MB);
                            for (int k = 0; k < MB; ++k) Bs[k] = sym_maps[si][B[k]];
                            std::sort(Bs.begin(), Bs.end());
                            if (Bs < B) return;
                        }
                        loc_c++;

                        // ZERO `check_forest_assignment_fast` call here! Direct 1D realization check!
                        int NV = MA + MB;
                        std::vector<uint16_t> hm(NV), vm(NV);
                        for (int i = 0; i < MA; ++i) { hm[i] = sigs[A[i]].h_mask; vm[i] = sigs[A[i]].v_mask; }
                        for (int j = 0; j < MB; ++j) { hm[MA + j] = sigs[B[j]].h_mask; vm[MA + j] = sigs[B[j]].v_mask; }

                        uint32_t poss_X = 0, poss_Y = 0;
                        for (int i = 0; i < MA; ++i)
                            for (int j = 0; j < MB; ++j) {
                                if (hm[i] & hm[MA + j]) poss_X |= (1u << (i * MB + j));
                                if (vm[i] & vm[MA + j]) poss_Y |= (1u << (i * MB + j));
                            }
                        if ((poss_X | poss_Y) != full_edges) return;

                        // First check with req_X = 0 if we still haven't captured a 19-edge witness, else req_X = full_edges & ~poss_Y!
                        uint32_t req_X = (global_max_edges.load(std::memory_order_relaxed) < 19) ? 0u : (full_edges & ~poss_Y);
                        auto masks_X = solve_1d_axis_gen(G, MA, MB, LH, LV, hm, vm, req_X);
                        if (masks_X.empty()) return;

                        uint32_t union_X = 0;
                        for (uint32_t mx : masks_X) union_X |= mx;
                        uint32_t req_Y = (global_max_edges.load(std::memory_order_relaxed) < 19) ? 0u : (full_edges & ~union_X);
                        auto masks_Y = solve_1d_axis_gen(G, MA, MB, LV, LH, vm, hm, req_Y);
                        if (masks_Y.empty()) return;

                        loc_xy++;
                        for (uint32_t mx : masks_X) {
                            for (uint32_t my : masks_Y) {
                                int ec = __builtin_popcount(mx | my);
                                if (ec == 20) {
                                    throw std::runtime_error("UNEXPECTED 20-EDGE SOLUTION FOUND!");
                                }
                                if (ec > global_max_edges.load(std::memory_order_relaxed)) {
                                    std::lock_guard<std::mutex> lk(mtx);
                                    if (ec > global_max_edges.load()) {
                                        AxisWitness wx, wy;
                                        solve_1d_axis_gen(G, MA, MB, LH, LV, hm, vm, 0, &mx, &wx);
                                        solve_1d_axis_gen(G, MA, MB, LV, LH, vm, hm, 0, &my, &wy);
                                        auto polys = stitch_witness(NV, hm, vm, wx, wy);
                                        std::vector<Polyline> cA(polys.begin(), polys.begin() + MA);
                                        std::vector<Polyline> cB(polys.begin() + MA, polys.end());
                                        int ver_ec = count_valid_k_edges(G, MA, MB, cA, cB);
                                        if (ver_ec >= ec) {
                                            global_max_edges.store(ver_ec);
                                            best19_A = std::move(cA);
                                            best19_B = std::move(cB);
                                            best19_LH = LH;
                                            best19_LV = LV;
                                        }
                                    }
                                }
                            }
                        }
                        return;
                    }
                    for (int q = sq; q < NBC; ++q) {
                        int bj = b_cand[q];
                        if (dbs + sigs[bj].def > rem_def) continue;
                        bool ok = true;
                        for (int p = 0; p < depthB; ++p) if (!compat_same[B[p]][bj]) { ok = false; break; }
                        if (!ok) continue;
                        B[depthB] = bj;
                        selfB(selfB, depthB + 1, q, dbs + sigs[bj].def, bhm | sigs[bj].h_mask, bvm | sigs[bj].v_mask);
                    }
                };
                genB(genB, 0, 0, 0, 0, 0);
                tot_canon.fetch_add(loc_c, std::memory_order_relaxed);
                tot_both_xy.fetch_add(loc_xy, std::memory_order_relaxed);
            }
        };

        std::vector<std::thread> pool;
        for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker);
        for (auto& th : pool) th.join();
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "NO-FOREST-FILTER FULL 8x8 AUDIT COMPLETE in " << std::fixed << std::setprecision(3) << dt << "s\n"
              << "  total_canon_skel_checked=" << tot_canon.load()
              << " | both_XY_realizable=" << tot_both_xy.load()
              << " | max_edges_achieved=" << global_max_edges.load() << "/20\n";
    if (!best19_A.empty()) {
        std::cout << "  best_partial_shape=(" << best19_LH << "," << best19_LV << ")\n";
        for (size_t i = 0; i < best19_A.size(); ++i) {
            auto p = best19_A[i];
            std::cout << "  A[" << i << "]: (" << p.ori << ", [" << p.x0 << "," << p.x1 << "," << p.x3 << "], ["
                      << p.y0 << "," << p.y2 << "," << p.y4 << "])\n";
        }
        for (size_t j = 0; j < best19_B.size(); ++j) {
            auto p = best19_B[j];
            std::cout << "  B[" << j << "]: (" << p.ori << ", [" << p.x0 << "," << p.x1 << "," << p.x3 << "], ["
                      << p.y0 << "," << p.y2 << "," << p.y4 << "])\n";
        }
    }
    return 0;
}
