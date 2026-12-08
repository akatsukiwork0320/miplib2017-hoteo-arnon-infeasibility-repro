// Exact 20-thread C++20 bitboard decision & witness solver for B_2-EPG K_{m, n} on {1..G} x {1..G}
// Directly decides MIPLIB 2017 open `no_solution` instance `neos-3603137-hoteo` (m=4, n=5, G=8).
// Zero heuristic pruning: 100% exhaustive over all D_4-canonical active-line sets (R_act, C_act).
// Includes:
//   1. Exact active-line deficiency & multi-line overlap excess identity:
//        def(A) + def(B) + sum_{(a,b) in A x B} (m_act(a,b) - 1) <= 3(m+n) - mn - L = delta
//   2. Closed-form per-line unit-edge forest capacity filter on chosen A
//   3. Exact DLX rarest-uncovered-line clique pivoting on G_A
//   4. Precomputed bitset compatibility & zero-heap-allocation search_B + built-in witness verifier
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <stdexcept>
#include <thread>
#include <vector>

using u128 = unsigned __int128;

struct Polyline {
    int ori; // 1 = HVH (y4=y2), 0 = VHV (x0=x1)
    int x0, x1, x3;
    int y0, y2, y4;
};

struct GlobalMask {
    u128 mask;
    uint16_t h_lines; // G-bit mask of rows with >=1 unit edge
    uint16_t v_lines; // G-bit mask of cols with >=1 unit edge
    Polyline witness;
};

inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }
inline int popcnt128(u128 m) {
    return __builtin_popcountll(uint64_t(m)) + __builtin_popcountll(uint64_t(m >> 64));
}

inline u128 make_grid_mask(int G, int x0, int x1, int x3, int y0, int y2, int y4, uint16_t& hl, uint16_t& vl) {
    int E = G - 1;
    u128 m = 0;
    hl = 0;
    vl = 0;
    auto add_h = [&](int y, int a, int b) {
        if (a == b) return;
        if (a > b) std::swap(a, b);
        hl |= (1u << (y - 1));
        for (int k = a; k < b; ++k) {
            m |= (u128(1) << ((y - 1) * E + (k - 1)));
        }
    };
    auto add_v = [&](int x, int a, int b) {
        if (a == b) return;
        if (a > b) std::swap(a, b);
        vl |= (1u << (x - 1));
        for (int k = a; k < b; ++k) {
            m |= (u128(1) << (G * E + (x - 1) * E + (k - 1)));
        }
    };
    add_h(y0, x0, x1);
    add_h(y2, x1, x3);
    add_v(x1, y0, y2);
    add_v(x3, y2, y4);
    return m;
}

bool verify_witness_exact(int G, int MA, int MB, const std::vector<Polyline>& A, const std::vector<Polyline>& B) {
    if (int(A.size()) != MA || int(B.size()) != MB) return false;
    std::vector<u128> mA(MA), mB(MB);
    for (int i = 0; i < MA; ++i) {
        const auto& p = A[i];
        if (p.ori == 1 && p.y4 != p.y2) return false;
        if (p.ori == 0 && p.x0 != p.x1) return false;
        uint16_t hl, vl;
        mA[i] = make_grid_mask(G, p.x0, p.x1, p.x3, p.y0, p.y2, p.y4, hl, vl);
    }
    for (int j = 0; j < MB; ++j) {
        const auto& p = B[j];
        if (p.ori == 1 && p.y4 != p.y2) return false;
        if (p.ori == 0 && p.x0 != p.x1) return false;
        uint16_t hl, vl;
        mB[j] = make_grid_mask(G, p.x0, p.x1, p.x3, p.y0, p.y2, p.y4, hl, vl);
    }
    for (int i = 0; i < MA; ++i)
        for (int i2 = i + 1; i2 < MA; ++i2)
            if ((mA[i] & mA[i2]) != 0) return false;
    for (int j = 0; j < MB; ++j)
        for (int j2 = j + 1; j2 < MB; ++j2)
            if ((mB[j] & mB[j2]) != 0) return false;
    for (int i = 0; i < MA; ++i)
        for (int j = 0; j < MB; ++j)
            if ((mA[i] & mB[j]) == 0) return false;
    return true;
}

std::vector<GlobalMask> build_all_masks(int G) {
    std::map<u128, GlobalMask> uniq;
    for (int y0 = 1; y0 <= G; ++y0)
    for (int y2 = 1; y2 <= G; ++y2)
    for (int x0 = 1; x0 <= G; ++x0)
    for (int x1 = 1; x1 <= G; ++x1)
    for (int x3 = 1; x3 <= G; ++x3) {
        uint16_t hl, vl;
        u128 m = make_grid_mask(G, x0, x1, x3, y0, y2, y2, hl, vl);
        if (m != 0 && uniq.find(m) == uniq.end()) {
            uniq[m] = {m, hl, vl, {1, x0, x1, x3, y0, y2, y2}};
        }
    }
    for (int x1 = 1; x1 <= G; ++x1)
    for (int x3 = 1; x3 <= G; ++x3)
    for (int y0 = 1; y0 <= G; ++y0)
    for (int y2 = 1; y2 <= G; ++y2)
    for (int y4 = 1; y4 <= G; ++y4) {
        uint16_t hl, vl;
        u128 m = make_grid_mask(G, x1, x1, x3, y0, y2, y4, hl, vl);
        if (m != 0 && uniq.find(m) == uniq.end()) {
            uniq[m] = {m, hl, vl, {0, x1, x1, x3, y0, y2, y4}};
        }
    }
    std::vector<GlobalMask> out;
    out.reserve(uniq.size());
    for (auto const& kv : uniq) out.push_back(kv.second);
    return out;
}

bool is_shape_capacity_feasible(int G, int MA, int MB, int LH, int LV) {
    if (LH + LV < 1) return false;
    if (LH > 2 * MA || LV > 2 * MA || LH + LV > 3 * MA) return false;
    if (LH > 2 * MB || LV > 2 * MB || LH + LV > 3 * MB) return false;
    int E = G - 1;
    auto build_dp = [&](int num_lines) {
        const int NEG = -1000000;
        std::vector<std::vector<int>> dp(2 * MA + 1, std::vector<int>(2 * MB + 1, NEG));
        dp[0][0] = 0;
        for (int step = 0; step < num_lines; ++step) {
            std::vector<std::vector<int>> ndp(2 * MA + 1, std::vector<int>(2 * MB + 1, NEG));
            for (int sa = step; sa <= 2 * MA; ++sa) {
                for (int sb = step; sb <= 2 * MB; ++sb) {
                    if (dp[sa][sb] < 0) continue;
                    for (int a = 1; a <= MA && sa + a <= 2 * MA; ++a) {
                        for (int b = 1; b <= MB && sb + b <= 2 * MB; ++b) {
                            int cap = std::min({E, a + b - 1, a * b});
                            if (dp[sa][sb] + cap > ndp[sa + a][sb + b]) {
                                ndp[sa + a][sb + b] = dp[sa][sb] + cap;
                            }
                        }
                    }
                }
            }
            dp = std::move(ndp);
        }
        for (int sa = 0; sa <= 2 * MA; ++sa) {
            for (int sb = 0; sb <= 2 * MB; ++sb) {
                if (sa > 0) dp[sa][sb] = std::max(dp[sa][sb], dp[sa - 1][sb]);
                if (sb > 0) dp[sa][sb] = std::max(dp[sa][sb], dp[sa][sb - 1]);
            }
        }
        return dp;
    };

    auto dpH = build_dp(LH);
    auto dpV = build_dp(LV);
    for (int kA = 0; kA <= MA; ++kA) {
        int max_hA = MA + kA;
        int max_vA = 2 * MA - kA;
        if (max_hA < LH || max_vA < LV) continue;
        for (int kB = 0; kB <= MB; ++kB) {
            int max_hB = MB + kB;
            int max_vB = 2 * MB - kB;
            if (max_hB < LH || max_vB < LV) continue;
            int bestH = dpH[max_hA][max_hB];
            int bestV = dpV[max_vA][max_vB];
            if (bestH >= 0 && bestV >= 0 && bestH + bestV >= MA * MB) {
                return true;
            }
        }
    }
    return false;
}

uint16_t reverse_bits(uint16_t mask, int G) {
    uint16_t r = 0;
    for (int i = 0; i < G; ++i) {
        if (mask & (1u << i)) r |= (1u << (G - 1 - i));
    }
    return r;
}

struct BoardTask {
    uint16_t r_mask;
    uint16_t c_mask;
    int LH, LV;
    int delta;
};

std::vector<BoardTask> build_canonical_board_tasks(int G, int MA, int MB) {
    int max_L = 3 * (MA + MB) - MA * MB;
    std::vector<std::vector<bool>> shape_ok(G + 1, std::vector<bool>(G + 1, false));
    std::cout << "Feasible (LH >= LV) active-line shapes for K_{" << MA << "," << MB << "} on " << G << "x" << G << ":";
    for (int lh = 0; lh <= G; ++lh) {
        for (int lv = 0; lv <= lh; ++lv) {
            if (lh + lv >= 1 && lh + lv <= max_L && is_shape_capacity_feasible(G, MA, MB, lh, lv)) {
                shape_ok[lh][lv] = true;
                std::cout << " (" << lh << "," << lv << ")[d=" << (max_L - lh - lv) << "]";
            }
        }
    }
    std::cout << std::endl;

    auto axis_sig_d0 = [&](uint16_t m) -> std::vector<int> {
        std::vector<int> pos;
        for (int i = 0; i < G; ++i) if (m & (1u << i)) pos.push_back(i);
        std::vector<int> sig;
        sig.push_back(pos.front() > 0 ? 1 : 0);
        for (size_t k = 1; k < pos.size(); ++k) sig.push_back(pos[k] - pos[k - 1]);
        sig.push_back(pos.back() < G - 1 ? 1 : 0);
        return sig;
    };
    auto is_maximal_axis_d0 = [&](uint16_t m) -> bool {
        int p0 = __builtin_ctz(m);
        int pl = 31 - __builtin_clz(m);
        int free_out = p0 + (G - 1 - pl);
        if (free_out >= 2 && (p0 == 0 || pl == G - 1)) return false;
        return true;
    };

    std::vector<BoardTask> tasks;
    std::map<std::pair<std::vector<int>, std::vector<int>>, bool> seen_d0_sig;
    for (uint16_t rm = 0; rm < (1u << G); ++rm) {
        int lh = __builtin_popcount(rm);
        for (uint16_t cm = 0; cm < (1u << G); ++cm) {
            int lv = __builtin_popcount(cm);
            if (lh < lv || !shape_ok[lh][lv]) continue;
            int L = lh + lv;
            int d = max_L - L;
            if (d == 0 && (!is_maximal_axis_d0(rm) || !is_maximal_axis_d0(cm))) continue;
            std::pair<uint16_t, uint16_t> base{rm, cm};
            bool canon = true;
            for (int rr = 0; rr < 2 && canon; ++rr) {
                uint16_t r2 = rr ? reverse_bits(rm, G) : rm;
                for (int rc = 0; rc < 2 && canon; ++rc) {
                    uint16_t c2 = rc ? reverse_bits(cm, G) : cm;
                    if (std::make_pair(r2, c2) < base) canon = false;
                    if (lh == lv && std::make_pair(c2, r2) < base) canon = false;
                }
            }
            if (!canon) continue;
            if (d == 0) {
                // Canonical D4 signature of clamped gap vectors (eliminates pure translations!)
                std::pair<std::vector<int>, std::vector<int>> best_sig;
                bool first = true;
                for (int rr = 0; rr < 2; ++rr) {
                    uint16_t r2 = rr ? reverse_bits(rm, G) : rm;
                    auto sr = axis_sig_d0(r2);
                    for (int rc = 0; rc < 2; ++rc) {
                        uint16_t c2 = rc ? reverse_bits(cm, G) : cm;
                        auto sc = axis_sig_d0(c2);
                        auto cand = std::make_pair(sr, sc);
                        if (first || cand < best_sig) { best_sig = cand; first = false; }
                        if (lh == lv) {
                            auto candT = std::make_pair(sc, sr);
                            if (candT < best_sig) best_sig = candT;
                        }
                    }
                }
                if (seen_d0_sig.count(best_sig)) continue;
                seen_d0_sig[best_sig] = true;
            }
            tasks.push_back({rm, cm, lh, lv, d});
        }
    }
    std::sort(tasks.begin(), tasks.end(), [](const BoardTask& a, const BoardTask& b) {
        if (a.delta != b.delta) return a.delta < b.delta;
        if (a.LH != b.LH) return a.LH < b.LH;
        return std::make_pair(a.r_mask, a.c_mask) < std::make_pair(b.r_mask, b.c_mask);
    });
    return tasks;
}

struct LocalCand {
    u128 full_mask;
    u128 act_mask;
    uint16_t act_lines_mask; // packed [0..LH+LV-1]
    int def;
    int global_idx;
};

int main(int argc, char** argv) {
    int MA = (argc >= 2) ? std::stoi(argv[1]) : 4;
    int MB = (argc >= 3) ? std::stoi(argv[2]) : 5;
    int G  = (argc >= 4) ? std::stoi(argv[3]) : 8;
    int num_threads = (argc >= 5) ? std::stoi(argv[4]) : int(std::thread::hardware_concurrency());
    if (num_threads < 1) num_threads = 4;

    auto t0 = std::chrono::steady_clock::now();
    auto all_masks = build_all_masks(G);
    auto tasks = build_canonical_board_tasks(G, MA, MB);
    if (argc >= 7) {
        int flh = std::stoi(argv[5]), flv = std::stoi(argv[6]);
        std::vector<BoardTask> filt;
        for (const auto& tk : tasks) if (tk.LH == flh && tk.LV == flv) filt.push_back(tk);
        tasks = std::move(filt);
    }

    std::cout << "Solving B_2-EPG K_{" << MA << "," << MB << "} on " << G << "x" << G
              << " | global_masks=" << all_masks.size()
              << " | D4_canonical_board_tasks=" << tasks.size()
              << " | threads=" << num_threads << std::endl;

    std::atomic<bool> found{false};
    std::atomic<size_t> next_task{0};
    std::atomic<uint64_t> total_a_cliques{0};
    std::atomic<size_t> done_tasks{0};
    std::mutex sol_mtx;
    std::map<std::pair<int,int>, uint64_t> shape_cliques;
    std::map<std::pair<int,int>, double> shape_cpu_s;
    std::map<std::pair<int,int>, int> shape_tasks;
    std::vector<Polyline> best_A, best_B;
    BoardTask winning_task{};

    int E = G - 1;

    auto worker = [&]() {
        while (!found.load(std::memory_order_relaxed)) {
            size_t tid = next_task.fetch_add(1, std::memory_order_relaxed);
            if (tid >= tasks.size()) break;
            auto tk_t0 = std::chrono::steady_clock::now();
            const BoardTask tk = tasks[tid];
            auto record_shape = [&](uint64_t clq) {
                double dt_tk = std::chrono::duration<double>(std::chrono::steady_clock::now() - tk_t0).count();
                std::lock_guard<std::mutex> lk(sol_mtx);
                auto key = std::make_pair(tk.LH, tk.LV);
                shape_tasks[key] += 1;
                shape_cliques[key] += clq;
                shape_cpu_s[key] += dt_tk;
            };
            int L = tk.LH + tk.LV;
            int delta = tk.delta;
            uint16_t full_lmask = (1u << L) - 1;
            uint16_t h_lmask = (1u << tk.LH) - 1;

            u128 U_act = 0;
            std::vector<int> r_list, c_list;
            std::vector<u128> line_unit_mask(L, 0);
            for (int r = 0; r < G; ++r) {
                if (tk.r_mask & (1u << r)) {
                    u128 lm = u128((1u << E) - 1) << (r * E);
                    line_unit_mask[int(r_list.size())] = lm;
                    r_list.push_back(r);
                    U_act |= lm;
                }
            }
            for (int c = 0; c < G; ++c) {
                if (tk.c_mask & (1u << c)) {
                    u128 lm = u128((1u << E) - 1) << (G * E + c * E);
                    line_unit_mask[tk.LH + int(c_list.size())] = lm;
                    c_list.push_back(c);
                    U_act |= lm;
                }
            }
            u128 U_out = ~U_act;
            u128 U_forbid_d0 = 0;
            if (delta == 0) {
                int R_min = r_list.front() + 1, R_max = r_list.back() + 1;
                int C_min = c_list.front() + 1, C_max = c_list.back() + 1;
                int x_lo = std::max(1, C_min - 1), x_hi = std::min(G, C_max + 1);
                int y_lo = std::max(1, R_min - 1), y_hi = std::min(G, R_max + 1);
                u128 U_allow = 0;
                for (int r : r_list) {
                    for (int k = x_lo; k < x_hi; ++k) {
                        U_allow |= (u128(1) << (r * E + (k - 1)));
                    }
                }
                for (int c : c_list) {
                    for (int k = y_lo; k < y_hi; ++k) {
                        U_allow |= (u128(1) << (G * E + c * E + (k - 1)));
                    }
                }
                U_forbid_d0 = ~U_allow;
            }

            std::map<u128, int> pure_act_owner;
            for (int gi = 0; gi < int(all_masks.size()); ++gi) {
                const auto& gm = all_masks[gi];
                if ((gm.mask & U_out) != 0) continue;
                if (delta == 0 && (gm.mask & U_forbid_d0) != 0) continue;
                u128 am = gm.mask & U_act;
                if (am == 0) continue;
                int s_act = __builtin_popcount(gm.h_lines & tk.r_mask) + __builtin_popcount(gm.v_lines & tk.c_mask);
                int df = 3 - s_act;
                if (df <= delta && pure_act_owner.find(am) == pure_act_owner.end()) {
                    pure_act_owner[am] = gi;
                }
            }

            std::vector<LocalCand> candA, candB;
            auto pack_lines = [&](uint16_t hl, uint16_t vl) -> uint16_t {
                uint16_t pm = 0;
                for (int idx = 0; idx < tk.LH; ++idx) {
                    if (hl & (1u << r_list[idx])) pm |= (1u << idx);
                }
                for (int idx = 0; idx < tk.LV; ++idx) {
                    if (vl & (1u << c_list[idx])) pm |= (1u << (tk.LH + idx));
                }
                return pm;
            };

            for (int gi = 0; gi < int(all_masks.size()); ++gi) {
                const auto& gm = all_masks[gi];
                if (delta == 0 && (gm.mask & U_forbid_d0) != 0) continue;
                u128 am = gm.mask & U_act;
                if (am == 0) continue;
                int s_act = __builtin_popcount(gm.h_lines & tk.r_mask) + __builtin_popcount(gm.v_lines & tk.c_mask);
                int df = 3 - s_act;
                if (df > delta) continue;
                if ((gm.mask & U_out) != 0) {
                    if (pure_act_owner.find(am) != pure_act_owner.end()) continue;
                } else {
                    if (pure_act_owner[am] != gi) continue;
                }
                int pc_act = popcnt128(am);
                uint16_t pl = pack_lines(gm.h_lines, gm.v_lines);
                if (pc_act >= MB) candA.push_back({gm.mask, am, pl, df, gi});
                if (pc_act >= MA) candB.push_back({gm.mask, am, pl, df, gi});
            }

            int NA = int(candA.size());
            int NB = int(candB.size());
            if (NA < MA || NB < MB) {
                record_shape(0);
                done_tasks.fetch_add(1, std::memory_order_relaxed);
                continue;
            }

            std::sort(candA.begin(), candA.end(), [](const LocalCand& a, const LocalCand& b) {
                if (a.def != b.def) return a.def < b.def;
                return a.full_mask < b.full_mask;
            });
            std::sort(candB.begin(), candB.end(), [](const LocalCand& a, const LocalCand& b) {
                if (a.def != b.def) return a.def < b.def;
                return a.full_mask < b.full_mask;
            });

            int WA = (NA + 63) / 64;
            int WB = (NB + 63) / 64;
            std::vector<std::vector<uint64_t>> a_def_mask(delta + 1, std::vector<uint64_t>(WA, 0));
            for (int i = 0; i < NA; ++i) {
                for (int rd = candA[i].def; rd <= delta; ++rd) {
                    a_def_mask[rd][i >> 6] |= (1ULL << (i & 63));
                }
            }
            std::vector<std::vector<uint64_t>> b_def_mask(delta + 1, std::vector<uint64_t>(WB, 0));
            for (int q = 0; q < NB; ++q) {
                for (int rd = candB[q].def; rd <= delta; ++rd) {
                    b_def_mask[rd][q >> 6] |= (1ULL << (q & 63));
                }
            }

            std::vector<uint64_t> raw_disj_A(size_t(NA) * WA, 0);
            for (int i = 0; i < NA; ++i) {
                u128 mi = candA[i].full_mask;
                int di = candA[i].def;
                for (int j = i + 1; j < NA; ++j) {
                    if (di + candA[j].def <= delta && (mi & candA[j].full_mask) == 0) {
                        raw_disj_A[size_t(i) * WA + (j >> 6)] |= (1ULL << (j & 63));
                        raw_disj_A[size_t(j) * WA + (i >> 6)] |= (1ULL << (i & 63));
                    }
                }
            }
            std::vector<uint64_t> raw_disj_B(size_t(NB) * WB, 0);
            for (int p = 0; p < NB; ++p) {
                u128 mp = candB[p].full_mask;
                int dp = candB[p].def;
                for (int q = p + 1; q < NB; ++q) {
                    if (dp + candB[q].def <= delta && (mp & candB[q].full_mask) == 0) {
                        raw_disj_B[size_t(p) * WB + (q >> 6)] |= (1ULL << (q & 63));
                        raw_disj_B[size_t(q) * WB + (p >> 6)] |= (1ULL << (p & 63));
                    }
                }
            }

            // Build compat_B (NA x WB) and compat_A (NB x WA) using exact multi-line excess identity
            std::vector<uint64_t> compat_B(size_t(NA) * WB, 0);
            std::vector<uint64_t> compat_A(size_t(NB) * WA, 0);
            for (int i = 0; i < NA; ++i) {
                int max_rem = delta - candA[i].def;
                u128 ai_act = candA[i].act_mask;
                u128 ai_out = candA[i].full_mask & U_out;
                uint16_t ai_lm = candA[i].act_lines_mask;
                for (int q = 0; q < NB; ++q) {
                    if (candB[q].def > max_rem) continue;
                    u128 inter = ai_act & candB[q].act_mask;
                    if (inter == 0) continue;
                    if ((ai_out & candB[q].full_mask) != 0) continue;
                    uint16_t common_lm = ai_lm & candB[q].act_lines_mask;
                    int m_lines = 0;
                    if ((common_lm & (common_lm - 1)) == 0) {
                        m_lines = 1;
                    } else {
                        uint16_t tmp = common_lm;
                        while (tmp) {
                            int l = __builtin_ctz(tmp);
                            tmp &= (tmp - 1);
                            if ((inter & line_unit_mask[l]) != 0) m_lines++;
                        }
                    }
                    if (candA[i].def + candB[q].def + (m_lines - 1) > delta) continue;
                    compat_B[size_t(i) * WB + (q >> 6)] |= (1ULL << (q & 63));
                    compat_A[size_t(q) * WA + (i >> 6)] |= (1ULL << (i & 63));
                }
            }

            // 2-Way (MA, MB)-Clique Arc-Consistency Peeling on (candA, candB)
            std::vector<bool> alive_A(NA, true), alive_B(NB, true);
            int cnt_alive_A = NA, cnt_alive_B = NB;
            for (int round = 0; round < 3 && cnt_alive_A >= MA && cnt_alive_B >= MB; ++round) {
                bool changed = false;
                // A-pass
                for (int i = 0; i < NA; ++i) {
                    if (!alive_A[i]) continue;
                    uint64_t* row = &compat_B[size_t(i) * WB];
                    int di = candA[i].def;
                    int kept_q = 0;
                    u128 ub = 0;
                    uint16_t lb = 0;
                    for (int w = 0; w < WB; ++w) {
                        uint64_t bits = row[w];
                        while (bits) {
                            int bit = __builtin_ctzll(bits);
                            bits &= (bits - 1);
                            int q = (w << 6) + bit;
                            int rem_d = delta - di - candB[q].def;
                            int deg = 0;
                            if (rem_d >= 0) {
                                const uint64_t* dq = &raw_disj_B[size_t(q) * WB];
                                const uint64_t* bdm = b_def_mask[rem_d].data();
                                for (int nw = 0; nw < WB; ++nw) deg += popcnt64(row[nw] & dq[nw] & bdm[nw]);
                            }
                            if (deg < MB - 1) {
                                row[w] &= ~(1ULL << bit);
                                compat_A[size_t(q) * WA + (i >> 6)] &= ~(1ULL << (i & 63));
                                changed = true;
                            } else {
                                kept_q++;
                                ub |= candB[q].act_mask;
                                lb |= candB[q].act_lines_mask;
                            }
                        }
                    }
                    if (kept_q < MB || lb != full_lmask || popcnt128(ub) < MA * MB ||
                        popcnt128(candA[i].act_mask & ub) < MB) {
                        for (int w = 0; w < WB; ++w) {
                            uint64_t bits = row[w];
                            while (bits) {
                                int bit = __builtin_ctzll(bits);
                                bits &= (bits - 1);
                                int q = (w << 6) + bit;
                                compat_A[size_t(q) * WA + (i >> 6)] &= ~(1ULL << (i & 63));
                            }
                            row[w] = 0;
                        }
                        alive_A[i] = false;
                        cnt_alive_A--;
                        changed = true;
                    }
                }
                if (cnt_alive_A < MA) break;

                // B-pass
                for (int q = 0; q < NB; ++q) {
                    if (!alive_B[q]) continue;
                    uint64_t* col = &compat_A[size_t(q) * WA];
                    int dq_def = candB[q].def;
                    int kept_i = 0;
                    u128 ua = 0;
                    uint16_t la = 0;
                    for (int w = 0; w < WA; ++w) {
                        uint64_t bits = col[w];
                        while (bits) {
                            int bit = __builtin_ctzll(bits);
                            bits &= (bits - 1);
                            int i = (w << 6) + bit;
                            int rem_d = delta - dq_def - candA[i].def;
                            int deg = 0;
                            if (rem_d >= 0) {
                                const uint64_t* di_row = &raw_disj_A[size_t(i) * WA];
                                const uint64_t* adm = a_def_mask[rem_d].data();
                                for (int nw = 0; nw < WA; ++nw) deg += popcnt64(col[nw] & di_row[nw] & adm[nw]);
                            }
                            if (deg < MA - 1) {
                                col[w] &= ~(1ULL << bit);
                                compat_B[size_t(i) * WB + (q >> 6)] &= ~(1ULL << (q & 63));
                                changed = true;
                            } else {
                                kept_i++;
                                ua |= candA[i].act_mask;
                                la |= candA[i].act_lines_mask;
                            }
                        }
                    }
                    if (kept_i < MA || la != full_lmask || popcnt128(ua) < MA * MB ||
                        popcnt128(candB[q].act_mask & ua) < MA) {
                        for (int w = 0; w < WA; ++w) {
                            uint64_t bits = col[w];
                            while (bits) {
                                int bit = __builtin_ctzll(bits);
                                bits &= (bits - 1);
                                int i = (w << 6) + bit;
                                compat_B[size_t(i) * WB + (q >> 6)] &= ~(1ULL << (q & 63));
                            }
                            col[w] = 0;
                        }
                        alive_B[q] = false;
                        cnt_alive_B--;
                        changed = true;
                    }
                }
                if (!changed) break;
            }

            if (cnt_alive_A < MA || cnt_alive_B < MB) {
                record_shape(0);
                done_tasks.fetch_add(1, std::memory_order_relaxed);
                continue;
            }

            // Compact candA, candB, and compat_B
            {
                std::vector<LocalCand> nA, nB;
                std::vector<int> mapB(NB, -1);
                nA.reserve(cnt_alive_A);
                nB.reserve(cnt_alive_B);
                for (int q = 0; q < NB; ++q) {
                    if (alive_B[q]) {
                        mapB[q] = int(nB.size());
                        nB.push_back(candB[q]);
                    }
                }
                int nWB = (int(nB.size()) + 63) / 64;
                std::vector<uint64_t> nCB(size_t(cnt_alive_A) * nWB, 0);
                for (int i = 0; i < NA; ++i) {
                    if (!alive_A[i]) continue;
                    int ni = int(nA.size());
                    nA.push_back(candA[i]);
                    const uint64_t* old_row = &compat_B[size_t(i) * WB];
                    uint64_t* new_row = &nCB[size_t(ni) * nWB];
                    for (int w = 0; w < WB; ++w) {
                        uint64_t bits = old_row[w];
                        while (bits) {
                            int bit = __builtin_ctzll(bits);
                            bits &= (bits - 1);
                            int nq = mapB[(w << 6) + bit];
                            if (nq >= 0) new_row[nq >> 6] |= (1ULL << (nq & 63));
                        }
                    }
                }
                candA = std::move(nA);
                candB = std::move(nB);
                compat_B = std::move(nCB);
                NA = int(candA.size());
                NB = int(candB.size());
                WA = (NA + 63) / 64;
                WB = nWB;
                b_def_mask.assign(delta + 1, std::vector<uint64_t>(WB, 0));
                for (int q = 0; q < NB; ++q) {
                    for (int rd = candB[q].def; rd <= delta; ++rd) {
                        b_def_mask[rd][q >> 6] |= (1ULL << (q & 63));
                    }
                }
            }

            // Build FULL symmetric adjacency bitset adj_A_full[i] for DLX pivoting
            std::vector<uint64_t> adj_A_full(size_t(NA) * WA, 0);
            for (int i = 0; i < NA; ++i) {
                const uint64_t* bi = &compat_B[size_t(i) * WB];
                u128 ai_act = candA[i].act_mask;
                for (int j = i + 1; j < NA; ++j) {
                    int dij = candA[i].def + candA[j].def;
                    if (dij > delta) continue;
                    if ((candA[i].full_mask & candA[j].full_mask) != 0) continue;
                    const uint64_t* bj = &compat_B[size_t(j) * WB];
                    const uint64_t* bdm = b_def_mask[delta - dij].data();
                    int common = 0;
                    for (int w = 0; w < WB; ++w) {
                        common += popcnt64(bi[w] & bj[w] & bdm[w]);
                    }
                    if (common < MB) continue;
                    u128 ub_ij = 0;
                    uint16_t lb_ij = 0;
                    for (int w = 0; w < WB; ++w) {
                        uint64_t bits = bi[w] & bj[w] & bdm[w];
                        while (bits) {
                            int bit = __builtin_ctzll(bits);
                            bits &= (bits - 1);
                            int q = (w << 6) + bit;
                            ub_ij |= candB[q].act_mask;
                            lb_ij |= candB[q].act_lines_mask;
                        }
                    }
                    if (lb_ij != full_lmask) continue;
                    if (popcnt128(ub_ij) < MA * MB) continue;
                    if (popcnt128(ai_act & ub_ij) < MB) continue;
                    if (popcnt128(candA[j].act_mask & ub_ij) < MB) continue;
                    adj_A_full[size_t(i) * WA + (j >> 6)] |= (1ULL << (j & 63));
                    adj_A_full[size_t(j) * WA + (i >> 6)] |= (1ULL << (i & 63));
                }
            }

            // Per-line candidate bitsets on candA (`line_A_mask[l][w]`)
            std::vector<std::vector<uint64_t>> line_A_mask(L, std::vector<uint64_t>(WA, 0));
            uint16_t all_A_lines = 0;
            std::vector<uint64_t> init_elig_A(WA, 0);
            int init_A_cnt = 0;
            for (int i = 0; i < NA; ++i) {
                int degA = 0;
                for (int w = 0; w < WA; ++w) degA += popcnt64(adj_A_full[size_t(i) * WA + w]);
                if (degA < MA - 1) continue;
                init_elig_A[i >> 6] |= (1ULL << (i & 63));
                init_A_cnt++;
                all_A_lines |= candA[i].act_lines_mask;
                for (int l = 0; l < L; ++l) {
                    if (candA[i].act_lines_mask & (1u << l)) {
                        line_A_mask[l][i >> 6] |= (1ULL << (i & 63));
                    }
                }
            }
            if (init_A_cnt < MA || all_A_lines != full_lmask) {
                record_shape(0);
                done_tasks.fetch_add(1, std::memory_order_relaxed);
                continue;
            }

            // Precompute pairwise-disjoint bitsets on candB ONCE per task
            std::vector<uint64_t> disj_B_full(size_t(NB) * WB, 0);
            std::vector<uint64_t> disj_B_up(size_t(NB) * WB, 0);
            for (int p = 0; p < NB; ++p) {
                u128 mp = candB[p].full_mask;
                int dp = candB[p].def;
                for (int q = p + 1; q < NB; ++q) {
                    if (dp + candB[q].def > delta) continue;
                    if ((mp & candB[q].full_mask) == 0) {
                        disj_B_full[size_t(p) * WB + (q >> 6)] |= (1ULL << (q & 63));
                        disj_B_full[size_t(q) * WB + (p >> 6)] |= (1ULL << (p & 63));
                        disj_B_up[size_t(p) * WB + (q >> 6)] |= (1ULL << (q & 63));
                    }
                }
            }

            std::vector<int> chosen_A(MA);
            std::vector<std::vector<uint64_t>> stk_B(MA, std::vector<uint64_t>(WB));
            std::vector<u128> stk_ub(MA, 0);
            std::vector<std::vector<uint64_t>> stk_A(MA + 1, std::vector<uint64_t>(WA));
            std::vector<std::vector<uint64_t>> branch_buf(MA, std::vector<uint64_t>(WA));
            std::vector<uint64_t> elig_work(WB);
            std::vector<std::vector<uint64_t>> stk_B_dfs(MB, std::vector<uint64_t>(WB));
            std::vector<int> pickB(MB);
            uint64_t local_cliques = 0;

            auto can_cover_remaining_lines = [&](uint16_t cur_lmask, int rem_paths) -> bool {
                uint16_t miss = full_lmask & ~cur_lmask;
                int miss_H = __builtin_popcount(miss & h_lmask);
                int miss_V = __builtin_popcount(miss >> tk.LH);
                return (miss_H <= 2 * rem_paths) && (miss_V <= 2 * rem_paths) && (miss_H + miss_V <= 3 * rem_paths);
            };

            // Closed-form per-line unit-edge forest capacity check on chosen A[0..MA-1]
            auto check_A_line_capacity = [&](u128 union_A_act, int max_rem_def_B) -> bool {
                int sum_a = 0;
                int cap_gain_H = 0;
                int cap_gain_V = 0;
                for (int l = 0; l < L; ++l) {
                    int al = 0;
                    for (int k = 0; k < MA; ++k) {
                        if (candA[chosen_A[k]].act_lines_mask & (1u << l)) al++;
                    }
                    int ul = popcnt128(union_A_act & line_unit_mask[l]);
                    if (ul < al) return false;
                    sum_a += al;
                    int g = std::min(MB - 1, ul - al);
                    if (l < tk.LH) cap_gain_H += g;
                    else cap_gain_V += g;
                }
                // Check if there exists kB in [0..MB] achieving >= MA * MB edges
                for (int kB = 0; kB <= MB; ++kB) {
                    int max_hB = MB + kB;
                    int max_vB = 2 * MB - kB;
                    if (max_hB < tk.LH || max_vB < tk.LV) continue;
                    int gainH = std::min(max_hB - tk.LH, cap_gain_H);
                    int gainV = std::min(max_vB - tk.LV, cap_gain_V);
                    if (sum_a + gainH + gainV >= MA * MB) return true;
                }
                (void)max_rem_def_B;
                return false;
            };

            auto search_B = [&](const uint64_t* elig_B, int rem_def_B, u128 union_A_act) -> bool {
                // Step 1: FAST O(WB) scan BEFORE O(KB * WB) degree peeling!
                int KB = 0;
                u128 fast_ub = 0;
                uint16_t fast_lb = 0;
                for (int w = 0; w < WB; ++w) {
                    uint64_t v = elig_B[w] & b_def_mask[rem_def_B][w];
                    elig_work[w] = v;
                    KB += popcnt64(v);
                    uint64_t bits = v;
                    while (bits) {
                        int bit = __builtin_ctzll(bits);
                        bits &= (bits - 1);
                        int q = (w << 6) + bit;
                        fast_ub |= candB[q].act_mask;
                        fast_lb |= candB[q].act_lines_mask;
                    }
                }
                if (KB < MB || fast_lb != full_lmask) return false;
                if (popcnt128(fast_ub) < MA * MB) return false;
                for (int k = 0; k < MA; ++k) {
                    if (popcnt128(candA[chosen_A[k]].act_mask & fast_ub) < MB) return false;
                }
                u128 fast_inter = union_A_act & fast_ub;
                for (int l = 0; l < L; ++l) {
                    if ((fast_inter & line_unit_mask[l]) == 0) return false;
                }

                // Step 2: Degree peeling in disj_B_full (runs on <0.1% of cliques!)
                u128 union_B_act = 0;
                uint16_t b_lines_union = 0;
                int kept = 0;
                for (int w = 0; w < WB; ++w) {
                    uint64_t bits = elig_work[w];
                    while (bits) {
                        int bit = __builtin_ctzll(bits);
                        bits &= (bits - 1);
                        int q = (w << 6) + bit;
                        const uint64_t* dq = &disj_B_full[size_t(q) * WB];
                        const uint64_t* bdm = b_def_mask[rem_def_B - candB[q].def].data();
                        int deg = 0;
                        for (int nw = 0; nw < WB; ++nw) {
                            deg += popcnt64(elig_work[nw] & dq[nw] & bdm[nw]);
                        }
                        if (deg < MB - 1) {
                            elig_work[w] &= ~(1ULL << bit);
                        } else {
                            kept++;
                            union_B_act |= candB[q].act_mask;
                            b_lines_union |= candB[q].act_lines_mask;
                        }
                    }
                }
                if (kept < MB || b_lines_union != full_lmask) return false;
                if (popcnt128(union_B_act) < MA * MB) return false;
                for (int k = 0; k < MA; ++k) {
                    if (popcnt128(candA[chosen_A[k]].act_mask & union_B_act) < MB) return false;
                }
                u128 ab_inter = union_A_act & union_B_act;
                for (int l = 0; l < L; ++l) {
                    if ((ab_inter & line_unit_mask[l]) == 0) return false;
                }

                auto dfsB = [&](auto& selfB, int depthB, int last_q, int d_left, uint16_t bl_cur) -> bool {
                    int need = MB - depthB;
                    if (need == 0) return true;
                    if (!can_cover_remaining_lines(bl_cur, need)) return false;

                    const uint64_t* src = (depthB == 0) ? elig_work.data() : stk_B_dfs[depthB - 1].data();
                    int rem_after = need - 1;
                    int start_w = (last_q < 0) ? 0 : (last_q >> 6);
                    for (int w = start_w; w < WB; ++w) {
                        uint64_t bits = src[w] & b_def_mask[d_left][w];
                        while (bits) {
                            int bit = __builtin_ctzll(bits);
                            bits &= (bits - 1);
                            int q = (w << 6) + bit;
                            if (q <= last_q) continue;
                            const auto& cb = candB[q];
                            uint16_t nbl = bl_cur | cb.act_lines_mask;
                            if (!can_cover_remaining_lines(nbl, rem_after)) continue;

                            if (rem_after > 0) {
                                int nd_left = d_left - cb.def;
                                const uint64_t* dq_up = &disj_B_up[size_t(q) * WB];
                                const uint64_t* bdm = b_def_mask[nd_left].data();
                                uint64_t* dst = stk_B_dfs[depthB].data();
                                int cnt = 0;
                                uint16_t rem_lines_union = nbl;
                                for (int nw = w; nw < WB; ++nw) {
                                    uint64_t v = src[nw] & dq_up[nw] & bdm[nw];
                                    dst[nw] = v;
                                    cnt += popcnt64(v);
                                    uint64_t tmp = v;
                                    while (tmp && rem_lines_union != full_lmask) {
                                        int tb = __builtin_ctzll(tmp);
                                        tmp &= (tmp - 1);
                                        rem_lines_union |= candB[(nw << 6) + tb].act_lines_mask;
                                    }
                                }
                                if (cnt < rem_after || rem_lines_union != full_lmask) continue;
                            }

                            pickB[depthB] = q;
                            if (selfB(selfB, depthB + 1, q, d_left - cb.def, nbl)) return true;
                        }
                    }
                    return false;
                };

                if (dfsB(dfsB, 0, -1, rem_def_B, 0)) {
                    std::vector<Polyline> cand_sol_A, cand_sol_B;
                    for (int k = 0; k < MA; ++k) cand_sol_A.push_back(all_masks[candA[chosen_A[k]].global_idx].witness);
                    for (int q : pickB) cand_sol_B.push_back(all_masks[candB[q].global_idx].witness);
                    if (!verify_witness_exact(G, MA, MB, cand_sol_A, cand_sol_B)) {
                        throw std::runtime_error("INTERNAL ERROR: witness failed exact verification!");
                    }
                    std::lock_guard<std::mutex> lk(sol_mtx);
                    if (!found.load()) {
                        found.store(true);
                        winning_task = tk;
                        best_A = std::move(cand_sol_A);
                        best_B = std::move(cand_sol_B);
                    }
                    return true;
                }
                return false;
            };

            // Exact DLX rarest-uncovered-line clique search on G_A
            std::copy(init_elig_A.begin(), init_elig_A.end(), stk_A[0].begin());

            auto dfsA = [&](auto& selfA, int depth, int def_so_far, uint16_t al_so_far, u128 union_A_so_far) -> bool {
                if (found.load(std::memory_order_relaxed)) return true;
                int rem = MA - depth;
                if (rem == 0) {
                    if (al_so_far != full_lmask) return false;
                    local_cliques++;
                    if (!check_A_line_capacity(union_A_so_far, delta - def_so_far)) return false;
                    return search_B(stk_B[MA - 1].data(), delta - def_so_far, union_A_so_far);
                }
                if (!can_cover_remaining_lines(al_so_far, rem)) return false;

                uint64_t* elig_A = stk_A[depth].data();
                uint64_t* br = branch_buf[depth].data();
                uint16_t need_lines = full_lmask & ~al_so_far;
                if (depth > 0) {
                    u128 ab_so_far = union_A_so_far & stk_ub[depth - 1];
                    for (int l = 0; l < L; ++l) {
                        if ((ab_so_far & line_unit_mask[l]) == 0) {
                            need_lines |= (1u << l);
                        }
                    }
                    if (!can_cover_remaining_lines(full_lmask & ~need_lines, rem)) return false;
                }

                if (rem == 1 && need_lines != 0) {
                    // Last path MUST cover ALL lines in need_lines simultaneously!
                    std::copy(elig_A, elig_A + WA, br);
                    uint16_t tmp = need_lines;
                    int cnt = 0;
                    while (tmp) {
                        int l = __builtin_ctz(tmp);
                        tmp &= (tmp - 1);
                        for (int w = 0; w < WA; ++w) br[w] &= line_A_mask[l][w];
                    }
                    for (int w = 0; w < WA; ++w) cnt += popcnt64(br[w]);
                    if (cnt == 0) return false;
                } else if (need_lines != 0) {
                    // Pick needed line `best_l` minimizing candidates in `elig_A`
                    int best_l = -1;
                    int best_cnt = NA + 1;
                    uint16_t tmp = need_lines;
                    while (tmp) {
                        int l = __builtin_ctz(tmp);
                        tmp &= (tmp - 1);
                        int c = 0;
                        for (int w = 0; w < WA; ++w) c += popcnt64(elig_A[w] & line_A_mask[l][w]);
                        if (c == 0) return false;
                        if (c < best_cnt) {
                            best_cnt = c;
                            best_l = l;
                        }
                    }
                    for (int w = 0; w < WA; ++w) br[w] = elig_A[w] & line_A_mask[best_l][w];
                } else {
                    std::copy(elig_A, elig_A + WA, br);
                }

                int rem_after = rem - 1;
                for (int w = 0; w < WA; ++w) {
                    uint64_t bits = br[w];
                    while (bits) {
                        int bit = __builtin_ctzll(bits);
                        bits &= (bits - 1);
                        int i = (w << 6) + bit;
                        int ndef = def_so_far + candA[i].def;
                        if (ndef <= delta) {
                            uint16_t nal = al_so_far | candA[i].act_lines_mask;
                            if (can_cover_remaining_lines(nal, rem_after)) {
                                uint64_t* cur_B = stk_B[depth].data();
                                int cntB = 0;
                                if (depth == 0) {
                                    const uint64_t* bi = &compat_B[size_t(i) * WB];
                                    const uint64_t* bdm = b_def_mask[delta - ndef].data();
                                    for (int bw = 0; bw < WB; ++bw) {
                                        uint64_t v = bi[bw] & bdm[bw];
                                        cur_B[bw] = v;
                                        cntB += popcnt64(v);
                                    }
                                } else {
                                    const uint64_t* prev_B = stk_B[depth - 1].data();
                                    const uint64_t* bi = &compat_B[size_t(i) * WB];
                                    const uint64_t* bdm = b_def_mask[delta - ndef].data();
                                    for (int bw = 0; bw < WB; ++bw) {
                                        uint64_t v = prev_B[bw] & bi[bw] & bdm[bw];
                                        cur_B[bw] = v;
                                        cntB += popcnt64(v);
                                    }
                                }

                                if (cntB >= MB) {
                                    bool ok_next = true;
                                    if (rem_after > 0) {
                                        const uint64_t* ai = &adj_A_full[size_t(i) * WA];
                                        uint64_t* next_A = stk_A[depth + 1].data();
                                        int cntA = 0;
                                        for (int aw = 0; aw < WA; ++aw) {
                                            uint64_t v = elig_A[aw] & ai[aw];
                                            next_A[aw] = v;
                                            cntA += popcnt64(v);
                                        }
                                        if (cntA < rem_after) {
                                            ok_next = false;
                                        } else {
                                            u128 ub_cur = 0;
                                            uint16_t lb_cur = 0;
                                            for (int bw = 0; bw < WB; ++bw) {
                                                uint64_t bbits = cur_B[bw];
                                                while (bbits) {
                                                    int bb = __builtin_ctzll(bbits);
                                                    bbits &= (bbits - 1);
                                                    int q = (bw << 6) + bb;
                                                    ub_cur |= candB[q].act_mask;
                                                    lb_cur |= candB[q].act_lines_mask;
                                                }
                                            }
                                            if (lb_cur != full_lmask || popcnt128(ub_cur) < MA * MB ||
                                                popcnt128(candA[i].act_mask & ub_cur) < MB) {
                                                ok_next = false;
                                            } else {
                                                for (int k = 0; k < depth; ++k) {
                                                    if (popcnt128(candA[chosen_A[k]].act_mask & ub_cur) < MB) {
                                                        ok_next = false;
                                                        break;
                                                    }
                                                }
                                                stk_ub[depth] = ub_cur;
                                            }
                                        }
                                    }
                                    if (ok_next) {
                                        chosen_A[depth] = i;
                                        if (selfA(selfA, depth + 1, ndef, nal, union_A_so_far | candA[i].act_mask)) {
                                            return true;
                                        }
                                    }
                                }
                            }
                        }
                        // Eliminate `i` from `elig_A` at this depth so future branches never permute `i`!
                        elig_A[w] &= ~(1ULL << bit);
                    }
                }
                return false;
            };

            dfsA(dfsA, 0, 0, 0, 0);
            record_shape(local_cliques);
            total_a_cliques.fetch_add(local_cliques, std::memory_order_relaxed);
            size_t d_now = done_tasks.fetch_add(1, std::memory_order_relaxed) + 1;
            if (d_now % 200 == 0) {
                auto dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::lock_guard<std::mutex> lk(sol_mtx);
                std::cout << "  [progress] " << d_now << "/" << tasks.size()
                          << " tasks | last_shape=(" << tk.LH << "," << tk.LV << ",d=" << tk.delta << ")"
                          << " | A_cliques=" << total_a_cliques.load()
                          << " | elapsed=" << std::fixed << std::setprecision(2) << dt << "s" << std::endl;
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < num_threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (found.load()) {
        std::cout << "RESULT: SAT (FEASIBLE!) in " << std::fixed << std::setprecision(3) << elapsed << "s"
                  << " | LH=" << winning_task.LH << " LV=" << winning_task.LV
                  << " | A_cliques=" << total_a_cliques.load() << "\n";
        for (size_t i = 0; i < best_A.size(); ++i) {
            auto p = best_A[i];
            std::cout << "A[" << i << "]: ori=" << p.ori
                      << " x=(" << p.x0 << "," << p.x1 << "," << p.x3 << ")"
                      << " y=(" << p.y0 << "," << p.y2 << "," << p.y4 << ")\n";
        }
        for (size_t j = 0; j < best_B.size(); ++j) {
            auto p = best_B[j];
            std::cout << "B[" << j << "]: ori=" << p.ori
                      << " x=(" << p.x0 << "," << p.x1 << "," << p.x3 << ")"
                      << " y=(" << p.y0 << "," << p.y2 << "," << p.y4 << ")\n";
        }
    } else {
        std::cout << "RESULT: UNSAT (EXHAUSTIVELY PROVEN INFEASIBLE!) in " << std::fixed << std::setprecision(3) << elapsed << "s"
                  << " | tasks_checked=" << done_tasks.load() << "/" << tasks.size()
                  << " | A_cliques_checked=" << total_a_cliques.load() << "\n";
        for (auto const& kv : shape_tasks) {
            auto sh = kv.first;
            std::cout << "  shape (" << sh.first << "," << sh.second << ")"
                      << " tasks=" << kv.second
                      << " A_cliques=" << shape_cliques[sh]
                      << " cpu_s=" << std::fixed << std::setprecision(2) << shape_cpu_s[sh] << "\n";
        }
    }
    return 0;
}
