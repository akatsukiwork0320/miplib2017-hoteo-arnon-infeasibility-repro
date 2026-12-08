// solve_arnon_skeleton_1d.cpp
// Paper.12 + Paper.14 Exact Skeleton-Factorized 1D Solver for B_3^m-EPG of K_{m,n} on Z^2 (and {1..11}^2).
//
// Key Theorem (Line-Independent Cartesian Factorization of Monotone 3-Bend Staircases):
// On the Universal Gap-3 Canonical Subgrid (R* = {2,5,...,3r-1}, C* = {2,5,...,3c-1}),
// every staircase mask M in U*(r, c) belongs to a canonical active-line skeleton sigma
// (~420-450 skeletons instead of ~11,250 masks!) whose realizations factorize as an
// EXACT Cartesian product across the r + c lines:
//     M(sigma) = prod_{l in M_line(sigma)} I_l(sigma).
// Startup self-verification explicitly reconstructs U_{sigma} prod_l I_l(sigma) and checks
// 100% bit-for-bit set equality with the raw brute-force universe U*(r, c)!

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
#include <unordered_map>
#include <unordered_set>
#include <vector>

struct Mask320 {
    uint64_t w[5];
    bool operator==(const Mask320& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3] && w[4] == o.w[4];
    }
    bool operator<(const Mask320& o) const {
        for (int i = 0; i < 5; ++i) if (w[i] != o.w[i]) return w[i] < o.w[i];
        return false;
    }
    bool empty() const { return (w[0] | w[1] | w[2] | w[3] | w[4]) == 0ULL; }
    void set_bit(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    bool test_bit(int b) const { return ((w[b >> 6] >> (b & 63)) & 1ULL) != 0ULL; }
};

struct Mask320Hasher {
    size_t operator()(const Mask320& m) const noexcept {
        uint64_t h = m.w[0] ^ (m.w[1] * 0x9e3779b97f4a7c15ULL) ^
                     (m.w[2] * 0xbf58476d1ce4e5b9ULL) ^ (m.w[3] * 0x94d049bb133111ebULL) ^
                     (m.w[4] * 0x2545f4914f6cdd1dULL);
        h ^= (h >> 30);
        h *= 0xbf58476d1ce4e5b9ULL;
        return static_cast<size_t>(h ^ (h >> 27));
    }
};

static inline bool intersects(const Mask320& a, const Mask320& b) {
    return ((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) |
            (a.w[2] & b.w[2]) | (a.w[3] & b.w[3]) | (a.w[4] & b.w[4])) != 0ULL;
}

static inline bool is_subset(const Mask320& a, const Mask320& b) {
    return ((a.w[0] & ~b.w[0]) | (a.w[1] & ~b.w[1]) |
            (a.w[2] & ~b.w[2]) | (a.w[3] & ~b.w[3]) | (a.w[4] & ~b.w[4])) == 0ULL;
}

static inline Mask320 bit_or(const Mask320& a, const Mask320& b) {
    return Mask320{{a.w[0] | b.w[0], a.w[1] | b.w[1], a.w[2] | b.w[2], a.w[3] | b.w[3], a.w[4] | b.w[4]}};
}

static inline Mask320 bit_and(const Mask320& a, const Mask320& b) {
    return Mask320{{a.w[0] & b.w[0], a.w[1] & b.w[1], a.w[2] & b.w[2], a.w[3] & b.w[3], a.w[4] & b.w[4]}};
}

static inline Mask320 bit_andnot(const Mask320& a, const Mask320& b) {
    return Mask320{{a.w[0] & ~b.w[0], a.w[1] & ~b.w[1], a.w[2] & ~b.w[2], a.w[3] & ~b.w[3], a.w[4] & ~b.w[4]}};
}

static inline int popcount320(const Mask320& a) {
    return __builtin_popcountll(a.w[0]) + __builtin_popcountll(a.w[1]) +
           __builtin_popcountll(a.w[2]) + __builtin_popcountll(a.w[3]) +
           __builtin_popcountll(a.w[4]);
}

struct Skeleton {
    uint32_t line_mask;
    int line_def;
    Mask320 core;       // intersection of all realizations (mandatory unit edges!)
    Mask320 max_reach;  // union of all realizations (maximum unit edges!)
    int min_pop;        // minimum total unit edges across realizations
    int max_pop;        // maximum total unit edges across realizations
    std::vector<int> core_edges;
    // For each line l in 0..r+c-1: allowed 1D uint32_t interval bitmasks (shifted to 0..len_l-1)
    std::vector<std::vector<uint32_t>> line_opts;
};

struct SkelUniverse {
    int r, c;
    int GX, GY;
    int h_per_row, v_per_col;
    int total_edges;
    int raw_N;
    int S; // number of skeletons!
    int W; // (S + 63) / 64
    std::vector<Mask320> line_unit_mask;
    std::vector<int> line_bit_offset;
    std::vector<int> line_bit_len;
    std::vector<Skeleton> skels;

    // Bitset tables over skeletons (width W):
    std::vector<uint64_t> core_disj;       // j whose Core is disjoint from Core[i]
    std::array<std::vector<uint64_t>, 4> reach_hit_cost; // j whose MaxReach hits MaxReach[i] AND Core-shared-dup <= d
    std::vector<uint64_t> maxreach_edge_has; // skeletons whose MaxReach contains unit edge e
    std::vector<uint64_t> core_edge_has;     // skeletons whose Core contains unit edge e
    std::vector<uint64_t> line_has;          // skeletons touching line l
    std::vector<std::vector<uint64_t>> def_le;
    std::vector<int> rot180_skel;
};

static inline int shared_lines_count_raw(int nlines, const std::vector<Mask320>& lum,
                                         const Mask320& a, const Mask320& b) {
    Mask320 ov = bit_and(a, b);
    int cnt = 0;
    for (int l = 0; l < nlines; ++l) {
        if (intersects(ov, lum[l])) ++cnt;
    }
    return cnt;
}

// Build raw Gap-3 masks (without min_len filter yet, then group into exact Cartesian skeletons!)
SkelUniverse build_skel_universe(int r, int c, int min_len, int max_single_def) {
    SkelUniverse U;
    U.r = r;
    U.c = c;
    U.GX = 3 * c;
    U.GY = 3 * r;
    U.h_per_row = U.GX - 1;
    U.v_per_col = U.GY - 1;
    const int n_hedges = r * U.h_per_row;
    U.total_edges = n_hedges + c * U.v_per_col;
    const int nlines = r + c;

    auto y_star = [](int ri) { return 3 * ri + 2; };
    auto x_star = [](int ci) { return 3 * ci + 2; };
    auto h_bit = [&](int ri, int x) { return ri * U.h_per_row + (x - 1); };
    auto v_bit = [&](int ci, int y) { return n_hedges + ci * U.v_per_col + (y - 1); };

    U.line_unit_mask.assign(nlines, Mask320{{0, 0, 0, 0, 0}});
    U.line_bit_offset.resize(nlines);
    U.line_bit_len.resize(nlines);
    for (int ri = 0; ri < r; ++ri) {
        U.line_bit_offset[ri] = ri * U.h_per_row;
        U.line_bit_len[ri] = U.h_per_row;
        for (int x = 1; x <= U.h_per_row; ++x) U.line_unit_mask[ri].set_bit(h_bit(ri, x));
    }
    for (int ci = 0; ci < c; ++ci) {
        U.line_bit_offset[r + ci] = n_hedges + ci * U.v_per_col;
        U.line_bit_len[r + ci] = U.v_per_col;
        for (int y = 1; y <= U.v_per_col; ++y) U.line_unit_mask[r + ci].set_bit(v_bit(ci, y));
    }

    std::vector<int> row_to_ri(U.GY + 1, -1), col_to_ci(U.GX + 1, -1);
    for (int ri = 0; ri < r; ++ri) row_to_ri[y_star(ri)] = ri;
    for (int ci = 0; ci < c; ++ci) col_to_ci[x_star(ci)] = ci;

    // 1. Collect raw ground-truth masks with pop >= min_len and def <= max_single_def
    std::unordered_set<Mask320, Mask320Hasher> raw_masks;
    raw_masks.reserve(32768);

    // Group generated masks by canonical anchor tuple key -> per-line option sets!
    // Key encodes (type_tag, a1, a2, a3, a4) so every key is guaranteed a pure Cartesian product across lines!
    using AnchorKey = std::array<int, 5>;
    std::map<AnchorKey, std::vector<std::vector<uint32_t>>> skel_map;

    auto add_skel_opt = [&](const AnchorKey& key, int n_used_lines,
                            const std::array<std::pair<int, uint32_t>, 4>& segs, int nsegs) {
        int def = 4 - n_used_lines;
        if (def > max_single_def) return;
        auto& vec = skel_map[key];
        if (vec.empty()) vec.resize(nlines);
        for (int s = 0; s < nsegs; ++s) {
            int l = segs[s].first;
            uint32_t m1d = segs[s].second;
            vec[l].push_back(m1d);
        }
    };

    auto h_seg1d = [](int x_lo, int x_hi) -> uint32_t {
        uint32_t m = 0;
        for (int x = x_lo; x < x_hi; ++x) m |= (1U << (x - 1));
        return m;
    };
    auto v_seg1d = [](int y_lo, int y_hi) -> uint32_t {
        uint32_t m = 0;
        for (int y = y_lo; y < y_hi; ++y) m |= (1U << (y - 1));
        return m;
    };

    // Enumerate exact raw masks AND classify every single one into its exact Cartesian anchor skeleton!
    auto record_raw = [&](const Mask320& m) {
        if (popcount320(m) < min_len) return;
        uint32_t lm = 0;
        for (int l = 0; l < nlines; ++l) if (intersects(m, U.line_unit_mask[l])) lm |= (1U << l);
        if (4 - __builtin_popcount(lm) <= max_single_def) raw_masks.insert(m);
    };

    // Raw ground-truth enumeration (identical to solve_arnon_universal_bitset.cpp!)
    for (int x1 = 1; x1 <= U.GX; ++x1) {
        int ci1 = col_to_ci[x1];
        for (int x3 = x1; x3 <= U.GX; ++x3) {
            int ci3 = col_to_ci[x3];
            for (int y2 = 1; y2 <= U.GY; ++y2) {
                int ri2 = row_to_ri[y2];
                if (ri2 == -1) continue;
                for (int y0 = 1; y0 <= y2; ++y0) {
                    int ri0 = row_to_ri[y0];
                    if (y0 < y2 && ci1 == -1) continue;
                    int x0_min = (ri0 != -1) ? 1 : x1;
                    int y4_max = (ci3 != -1) ? U.GY : y2;
                    for (int x0 = x0_min; x0 <= x1; ++x0) {
                        for (int y4 = y2; y4 <= y4_max; ++y4) {
                            Mask320 m{{0, 0, 0, 0, 0}};
                            if (x0 < x1) for (int x = x0; x < x1; ++x) m.set_bit(h_bit(ri0, x));
                            if (y0 < y2) for (int y = y0; y < y2; ++y) m.set_bit(v_bit(ci1, y));
                            if (x1 < x3) for (int x = x1; x < x3; ++x) m.set_bit(h_bit(ri2, x));
                            if (y2 < y4) for (int y = y2; y < y4; ++y) m.set_bit(v_bit(ci3, y));
                            if (!m.empty()) record_raw(m);
                        }
                    }
                }
            }
        }
    }
    if (max_single_def >= 3) {
        for (int ci = 0; ci < c; ++ci) {
            for (int y0 = 1; y0 <= U.GY; ++y0)
                for (int y4 = y0 + min_len; y4 <= U.GY; ++y4) {
                    Mask320 m{{0, 0, 0, 0, 0}};
                    for (int y = y0; y < y4; ++y) m.set_bit(v_bit(ci, y));
                    record_raw(m);
                }
        }
        for (int ri = 0; ri < r; ++ri) {
            for (int x0 = 1; x0 <= U.GX; ++x0)
                for (int x3 = x0 + min_len; x3 <= U.GX; ++x3) {
                    Mask320 m{{0, 0, 0, 0, 0}};
                    for (int x = x0; x < x3; ++x) m.set_bit(h_bit(ri, x));
                    record_raw(m);
                }
        }
    }
    for (int x1 = 1; x1 <= U.GX; ++x1) {
        int ci1 = col_to_ci[x1];
        for (int x3 = x1; x3 <= U.GX; ++x3) {
            int ci3 = col_to_ci[x3];
            for (int y2 = 1; y2 <= U.GY; ++y2) {
                int ri2 = row_to_ri[y2];
                if (ri2 == -1) continue;
                int y0_min = (ci1 != -1) ? 1 : y2;
                for (int y4 = y2; y4 <= U.GY; ++y4) {
                    int ri4 = row_to_ri[y4];
                    if (y2 < y4 && ci3 == -1) continue;
                    int x5_max = (ri4 != -1) ? U.GX : x3;
                    for (int y0 = y0_min; y0 <= y2; ++y0) {
                        for (int x5 = x3; x5 <= x5_max; ++x5) {
                            Mask320 m{{0, 0, 0, 0, 0}};
                            if (y0 < y2) for (int y = y0; y < y2; ++y) m.set_bit(v_bit(ci1, y));
                            if (x1 < x3) for (int x = x1; x < x3; ++x) m.set_bit(h_bit(ri2, x));
                            if (y2 < y4) for (int y = y2; y < y4; ++y) m.set_bit(v_bit(ci3, y));
                            if (x3 < x5) for (int x = x3; x < x5; ++x) m.set_bit(h_bit(ri4, x));
                            if (!m.empty()) record_raw(m);
                        }
                    }
                }
            }
        }
    }
    U.raw_N = static_cast<int>(raw_masks.size());

    // 2. Cleanly construct the exact Cartesian Skeleton family:
    // Type 1 (4-line HVHV, def=0): r1 < r2, c1 < c2
    for (int r1 = 0; r1 < r; ++r1)
        for (int r2 = r1 + 1; r2 < r; ++r2)
            for (int c1 = 0; c1 < c; ++c1)
                for (int c2 = c1 + 1; c2 < c; ++c2) {
                    AnchorKey k{1, r1, r2, c1, c2};
                    for (int x0 = 1; x0 < x_star(c1); ++x0)
                        add_skel_opt(k, 4, {{{r1, h_seg1d(x0, x_star(c1))},
                                             {r + c1, v_seg1d(y_star(r1), y_star(r2))},
                                             {r2, h_seg1d(x_star(c1), x_star(c2))},
                                             {r + c2, v_seg1d(y_star(r2), y_star(r2) + 1)}}}, 4);
                    for (int y4 = y_star(r2) + 1; y4 <= U.GY; ++y4)
                        add_skel_opt(k, 4, {{{r + c2, v_seg1d(y_star(r2), y4)}}}, 1);
                }

    // Type 2 (4-line VHVH, def=0): r1 < r2, c1 < c2
    for (int r1 = 0; r1 < r; ++r1)
        for (int r2 = r1 + 1; r2 < r; ++r2)
            for (int c1 = 0; c1 < c; ++c1)
                for (int c2 = c1 + 1; c2 < c; ++c2) {
                    AnchorKey k{2, r1, r2, c1, c2};
                    for (int y0 = 1; y0 < y_star(r1); ++y0)
                        add_skel_opt(k, 4, {{{r + c1, v_seg1d(y0, y_star(r1))},
                                             {r1, h_seg1d(x_star(c1), x_star(c2))},
                                             {r + c2, v_seg1d(y_star(r1), y_star(r2))},
                                             {r2, h_seg1d(x_star(c2), x_star(c2) + 1)}}}, 4);
                    for (int x5 = x_star(c2) + 1; x5 <= U.GX; ++x5)
                        add_skel_opt(k, 4, {{{r2, h_seg1d(x_star(c2), x5)}}}, 1);
                }

    // Type 3 (3-line HVH, def=1): r1 < r2, c1
    if (max_single_def >= 1) {
        for (int r1 = 0; r1 < r; ++r1)
            for (int r2 = r1 + 1; r2 < r; ++r2)
                for (int c1 = 0; c1 < c; ++c1) {
                    AnchorKey k{3, r1, r2, c1, 0};
                    for (int x0 = 1; x0 < x_star(c1); ++x0)
                        add_skel_opt(k, 3, {{{r1, h_seg1d(x0, x_star(c1))},
                                             {r + c1, v_seg1d(y_star(r1), y_star(r2))},
                                             {r2, h_seg1d(x_star(c1), x_star(c1) + 1)}}}, 3);
                    for (int x5 = x_star(c1) + 1; x5 <= U.GX; ++x5)
                        add_skel_opt(k, 3, {{{r2, h_seg1d(x_star(c1), x5)}}}, 1);
                }
        // Type 4 (3-line VHV, def=1): r1, c1 < c2
        for (int r1 = 0; r1 < r; ++r1)
            for (int c1 = 0; c1 < c; ++c1)
                for (int c2 = c1 + 1; c2 < c; ++c2) {
                    AnchorKey k{4, r1, c1, c2, 0};
                    for (int y0 = 1; y0 < y_star(r1); ++y0)
                        add_skel_opt(k, 3, {{{r + c1, v_seg1d(y0, y_star(r1))},
                                             {r1, h_seg1d(x_star(c1), x_star(c2))},
                                             {r + c2, v_seg1d(y_star(r1), y_star(r1) + 1)}}}, 3);
                    for (int y4 = y_star(r1) + 1; y4 <= U.GY; ++y4)
                        add_skel_opt(k, 3, {{{r + c2, v_seg1d(y_star(r1), y4)}}}, 1);
                }
    }

    // Type 5..8 (2-line L/T-paths, def=2): row r1, col c1
    // Note: in HVHV with y0==y2==y*(r1), H1 U H2 = [x0, x*(c2)] on r1 and V2 = [y*(r1), y4] on c2 (L-bend left+up);
    // in VHVH with y2==y4==y*(r1), V1 = [y0, y*(r1)] on c1 and H2 U H3 = [x*(c1), x5] on r1 (L-bend down+right);
    // PLUS what if x1==x3==x*(c1) and y0==y*(r1) < y2 < y4? V1 U V2 = [y*(r1), y4] on c1 and H1 = [x0, x*(c1)] on r1 (same left+up!);
    // PLUS what if HVHV has H1 empty (x0=x1=x*(c1)), V1=[y0,y*(r1)] on c1, H2=[x*(c1), x3] on r1, V2 empty (y4=y*(r1))? (same down+right!);
    // PLUS T-like step? Wait: what if HVHV has y0=y2=y*(r1), x0 < x1 <= x*(c2), V2=[y*(r1), y4] on c2? Still [x0, x*(c2)] on r1 (left+up)!
    // Wait: what if HVHV has x1=x3=x*(c1), H1=[x0, x*(c1)] on r1, AND y0=y*(r1)? Still left+up!
    // What if VHVH has x1=x3=x*(c1), y0 < y*(r1) < y4=y*(r1)? No, y0 < y4=y*(r1) is [y0, y*(r1)] on c1 and H3=[x*(c1), x5] on r1 (down+right)!
    // WAIT: What if VHVH has x1=x3=x*(c1), y0 < y2=y*(r1) < y4 (NOT in R*), and H3 empty (x5=x*(c1))? That's 0-bend pure vertical!
    // What if VHVH has x1=x3=x*(c1), y0 < y2 < y4=y*(r1), H2 empty, H3=[x*(c1), x5] on r1? Still [y0, y*(r1)] on c1 + [x*(c1), x5] on r1 (down+right)!
    // What if HVHV has y0=y2=y*(r1), x0 < x1 < x3 (NOT in C*), and V2 empty? 0-bend pure horizontal!
    // What if VHVH has y2=y4=y*(r1), V1=[y0, y*(r1)] on c1, H2=[x*(c1), x*(c2)] on r1, V2=[y*(r1), y*(r1)] empty, H3=[x*(c2), x5]? Still [x*(c1), x5] on r1!
    // WAIT: Can a path touch 1 row r1 and 1 col c1 and cross THROUGH (c1, r1) in one direction and bend in the other?!
    // Check: ori=1, y0=y2=y*(r1), x0 < x1 (in C*?) -> V1 is empty [y0,y0], so V2 is at x3=x*(c1), H1 U H2 = [x0, x*(c1)] -> ONLY left of c1!
    // Check: ori=1, x1=x3=x*(c1), y0 < y2=y*(r1) < y4: H1 must be empty if y0 not in R*; if y0 IS in R*, that's 2 rows! If H1 empty, H2 is empty [x1,x1], so NO H-segment!
    // Therefore ONLY TWO 2-line L-shapes exist per (r1, c1): (Left on r1 + Up on c1) and (Down on c1 + Right on r1)!
    if (max_single_def >= 2) {
        for (int r1 = 0; r1 < r; ++r1)
            for (int c1 = 0; c1 < c; ++c1) {
                AnchorKey k1{5, r1, c1, 0, 0}; // Left on r1 + Up on c1
                for (int x0 = 1; x0 < x_star(c1); ++x0)
                    add_skel_opt(k1, 2, {{{r1, h_seg1d(x0, x_star(c1))},
                                          {r + c1, v_seg1d(y_star(r1), y_star(r1) + 1)}}}, 2);
                for (int y4 = y_star(r1) + 1; y4 <= U.GY; ++y4)
                    add_skel_opt(k1, 2, {{{r + c1, v_seg1d(y_star(r1), y4)}}}, 1);

                AnchorKey k2{6, r1, c1, 0, 0}; // Down on c1 + Right on r1
                for (int y0 = 1; y0 < y_star(r1); ++y0)
                    add_skel_opt(k2, 2, {{{r + c1, v_seg1d(y0, y_star(r1))},
                                          {r1, h_seg1d(x_star(c1), x_star(c1) + 1)}}}, 2);
                for (int x5 = x_star(c1) + 1; x5 <= U.GX; ++x5)
                    add_skel_opt(k2, 2, {{{r1, h_seg1d(x_star(c1), x5)}}}, 1);
            }
    }

    // Type 7..8 (1-line 0-bend segments, def=3):
    if (max_single_def >= 3) {
        for (int r1 = 0; r1 < r; ++r1) {
            AnchorKey k{7, r1, 0, 0, 0};
            for (int x0 = 1; x0 <= U.GX; ++x0)
                for (int x3 = x0 + min_len; x3 <= U.GX; ++x3)
                    add_skel_opt(k, 1, {{{r1, h_seg1d(x0, x3)}}}, 1);
        }
        for (int c1 = 0; c1 < c; ++c1) {
            AnchorKey k{8, c1, 0, 0, 0};
            for (int y0 = 1; y0 <= U.GY; ++y0)
                for (int y4 = y0 + min_len; y4 <= U.GY; ++y4)
                    add_skel_opt(k, 1, {{{r + c1, v_seg1d(y0, y4)}}}, 1);
        }
    }

    // Deduplicate each line's 1D options, filter out skeletons whose max_pop < min_len,
    // and VERIFY 100% EXACT RECONSTRUCTION of `raw_masks`!
    std::unordered_set<Mask320, Mask320Hasher> recon_masks;
    recon_masks.reserve(raw_masks.size() * 2 + 64);

    for (auto& [key, vec] : skel_map) {
        Skeleton sk{};
        sk.line_mask = 0;
        sk.line_opts.resize(nlines);
        sk.core = Mask320{{0, 0, 0, 0, 0}};
        sk.max_reach = Mask320{{0, 0, 0, 0, 0}};
        sk.min_pop = 0;
        sk.max_pop = 0;

        std::vector<int> touched_lines;
        for (int l = 0; l < nlines; ++l) {
            auto& opts = vec[l];
            if (opts.empty()) continue;
            std::sort(opts.begin(), opts.end());
            opts.erase(std::unique(opts.begin(), opts.end()), opts.end());
            // Sort line_opts by ascending popcount!
            std::sort(opts.begin(), opts.end(), [](uint32_t a, uint32_t b) {
                int pa = __builtin_popcount(a), pb = __builtin_popcount(b);
                return (pa != pb) ? (pa < pb) : (a < b);
            });
            sk.line_mask |= (1U << l);
            sk.line_opts[l] = opts;
            touched_lines.push_back(l);

            uint32_t inter1d = ~0U, union1d = 0U;
            int min_p = 1000, max_p = 0;
            for (uint32_t m1d : opts) {
                inter1d &= m1d;
                union1d |= m1d;
                int p = __builtin_popcount(m1d);
                if (p < min_p) min_p = p;
                if (p > max_p) max_p = p;
            }
            sk.min_pop += min_p;
            sk.max_pop += max_p;
            const int off = U.line_bit_offset[l];
            for (int b = 0; b < U.line_bit_len[l]; ++b) {
                if ((inter1d >> b) & 1U) sk.core.set_bit(off + b);
                if ((union1d >> b) & 1U) sk.max_reach.set_bit(off + b);
            }
        }
        sk.line_def = 4 - __builtin_popcount(sk.line_mask);
        if (sk.max_pop < min_len || sk.line_def > max_single_def) continue;

        for (int w = 0; w < 5; ++w) {
            uint64_t x = sk.core.w[w];
            while (x) {
                sk.core_edges.push_back((w << 6) + __builtin_ctzll(x));
                x &= (x - 1);
            }
        }
        U.skels.push_back(sk);

        // Enumerate Cartesian product of touched_lines to verify exact bijection with raw_masks!
        auto enum_prod = [&](auto& self, size_t ti, Mask320 cur, int cur_pop) -> void {
            if (ti == touched_lines.size()) {
                if (cur_pop >= min_len) recon_masks.insert(cur);
                return;
            }
            int l = touched_lines[ti];
            int off = U.line_bit_offset[l];
            for (uint32_t m1d : sk.line_opts[l]) {
                Mask320 nxt = cur;
                uint32_t tmp = m1d;
                int addp = __builtin_popcount(tmp);
                while (tmp) {
                    int b = __builtin_ctz(tmp);
                    nxt.set_bit(off + b);
                    tmp &= (tmp - 1);
                }
                self(self, ti + 1, nxt, cur_pop + addp);
            }
        };
        enum_prod(enum_prod, 0, Mask320{{0, 0, 0, 0, 0}}, 0);
    }

    if (recon_masks.size() != raw_masks.size() || recon_masks != raw_masks) {
        std::fprintf(stderr, "FATAL BIJECTION MISMATCH on (r=%d,c=%d): recon=%zu vs raw=%zu!\n",
                     r, c, recon_masks.size(), raw_masks.size());
        std::exit(2);
    }

    U.S = static_cast<int>(U.skels.size());
    U.W = (U.S + 63) / 64;
    U.core_disj.assign(static_cast<size_t>(U.S) * U.W, 0ULL);
    for (int d = 0; d < 4; ++d) U.reach_hit_cost[d].assign(static_cast<size_t>(U.S) * U.W, 0ULL);
    U.maxreach_edge_has.assign(static_cast<size_t>(U.total_edges) * U.W, 0ULL);
    U.core_edge_has.assign(static_cast<size_t>(U.total_edges) * U.W, 0ULL);
    U.line_has.assign(static_cast<size_t>(nlines) * U.W, 0ULL);
    U.def_le.assign(max_single_def + 1, std::vector<uint64_t>(U.W, 0ULL));

    for (int i = 0; i < U.S; ++i) {
        const auto& si = U.skels[i];
        for (int b = 0; b < U.total_edges; ++b) {
            if (si.max_reach.test_bit(b))
                U.maxreach_edge_has[static_cast<size_t>(b) * U.W + (i >> 6)] |= (1ULL << (i & 63));
            if (si.core.test_bit(b))
                U.core_edge_has[static_cast<size_t>(b) * U.W + (i >> 6)] |= (1ULL << (i & 63));
        }
        for (int l = 0; l < nlines; ++l) {
            if ((si.line_mask >> l) & 1U)
                U.line_has[static_cast<size_t>(l) * U.W + (i >> 6)] |= (1ULL << (i & 63));
        }
        for (int d = si.line_def; d <= max_single_def; ++d) {
            U.def_le[d][i >> 6] |= (1ULL << (i & 63));
        }
        for (int j = 0; j < U.S; ++j) {
            const auto& sj = U.skels[j];
            if (!intersects(si.core, sj.core)) {
                U.core_disj[static_cast<size_t>(i) * U.W + (j >> 6)] |= (1ULL << (j & 63));
            }
            if (intersects(si.max_reach, sj.max_reach)) {
                // Minimum mandatory duplicate shared lines is max(0, shared_lines(core[i], core[j]) - 1)!
                int min_dup = std::max(0, shared_lines_count_raw(nlines, U.line_unit_mask, si.core, sj.core) - 1);
                for (int d = min_dup; d < 4; ++d) {
                    U.reach_hit_cost[d][static_cast<size_t>(i) * U.W + (j >> 6)] |= (1ULL << (j & 63));
                }
            }
        }
    }

    // Map each skeleton under 180-degree rotation via its (core, max_reach) pair!
    auto rot180_mask = [&](const Mask320& m) {
        Mask320 out{{0, 0, 0, 0, 0}};
        for (int ri = 0; ri < r; ++ri)
            for (int x = 1; x <= U.h_per_row; ++x)
                if (m.test_bit(h_bit(ri, x))) out.set_bit(h_bit(r - 1 - ri, U.GX - x));
        for (int ci = 0; ci < c; ++ci)
            for (int y = 1; y <= U.v_per_col; ++y)
                if (m.test_bit(v_bit(ci, y))) out.set_bit(v_bit(c - 1 - ci, U.GY - y));
        return out;
    };
    U.rot180_skel.assign(U.S, -1);
    for (int i = 0; i < U.S; ++i) {
        Mask320 rc = rot180_mask(U.skels[i].core);
        Mask320 rm = rot180_mask(U.skels[i].max_reach);
        for (int j = 0; j < U.S; ++j) {
            if (U.skels[j].core == rc && U.skels[j].max_reach == rm &&
                U.skels[j].line_mask != 0) {
                U.rot180_skel[i] = j;
                break;
            }
        }
        if (U.rot180_skel[i] == -1) {
            std::fprintf(stderr, "FATAL: rot180 skeleton closure failed on (r=%d,c=%d) skel=%d!\n", r, c, i);
            std::exit(2);
        }
    }
    return U;
}

static inline int bitset_popcount(const uint64_t* b, int W) {
    int s = 0;
    for (int w = 0; w < W; ++w) s += __builtin_popcountll(b[w]);
    return s;
}

static inline int bitset_and_popcount(const uint64_t* a, const uint64_t* b, int W) {
    int s = 0;
    for (int w = 0; w < W; ++w) s += __builtin_popcountll(a[w] & b[w]);
    return s;
}

// Compute trimmed max_reach of skeleton `sid` given `other_core_union` (the union of Cores of
// all ALREADY-CHOSEN OTHER same-part skeletons!), AND check that total remaining max_pop >= req_min_len!
static inline bool compute_trimmed_reach(const SkelUniverse& U, int sid, const Mask320& other_core,
                                         int req_min_len, Mask320& out_reach) {
    const auto& sk = U.skels[sid];
    if (intersects(sk.core, other_core)) return false;
    out_reach = Mask320{{0, 0, 0, 0, 0}};
    int max_p_sum = 0;
    uint32_t lm = sk.line_mask;
    while (lm) {
        int l = __builtin_ctz(lm);
        lm &= (lm - 1);
        const int off = U.line_bit_offset[l];
        const int len = U.line_bit_len[l];
        // Extract 1D blocked bits from other_core on line l
        uint32_t blocked1d = 0U;
        for (int b = 0; b < len; ++b) {
            if (other_core.test_bit(off + b)) blocked1d |= (1U << b);
        }
        uint32_t union1d = 0U;
        int best_p = -1;
        for (uint32_t m1d : sk.line_opts[l]) {
            if ((m1d & blocked1d) == 0U) {
                union1d |= m1d;
                int p = __builtin_popcount(m1d);
                if (p > best_p) best_p = p;
            }
        }
        if (best_p < 0) return false;
        max_p_sum += best_p;
        while (union1d) {
            int b = __builtin_ctz(union1d);
            out_reach.set_bit(off + b);
            union1d &= (union1d - 1);
        }
    }
    return max_p_sum >= req_min_len;
}

// Exact 1D Line-by-Line Realizability Check at a Complete Skeleton Leaf (A_skel[0..m-1], B_skel[0..n-1])!
// Note: Even though skeletons allow multiple realizations per path, every path's choices are
// 100% INDEPENDENT across lines (except total path length >= n or >= m, which is AUTOMATICALLY
// satisfied by ANY realization that actually intersects all n opposite-part pairwise-disjoint paths!!).
static bool verify_leaf_1d_exact(const SkelUniverse& U, int m, int n,
                                 const std::vector<int>& A_skel, const std::vector<int>& B_skel) {
    const int nlines = U.r + U.c;
    const uint64_t target_mask = (m * n == 64) ? ~0ULL : ((1ULL << (m * n)) - 1ULL);

    std::vector<std::vector<uint64_t>> line_edge_sets(nlines);
    uint64_t global_possible = 0ULL;

    for (int l = 0; l < nlines; ++l) {
        std::vector<int> a_loc, b_loc;
        for (int i = 0; i < m; ++i) if ((U.skels[A_skel[i]].line_mask >> l) & 1U) a_loc.push_back(i);
        for (int j = 0; j < n; ++j) if ((U.skels[B_skel[j]].line_mask >> l) & 1U) b_loc.push_back(j);

        if (a_loc.empty() && b_loc.empty()) continue;

        // Enumerate all pairwise-disjoint 1D assignments for A on line l (keep inclusion-maximal tuples!)
        const int ka = static_cast<int>(a_loc.size());
        const int kb = static_cast<int>(b_loc.size());
        std::vector<std::array<uint32_t, 8>> a_tuples, b_tuples;
        std::array<uint32_t, 8> cur_tup{};

        auto gen_side = [&](const std::vector<int>& loc, const std::vector<int>& skel_ids,
                            std::vector<std::array<uint32_t, 8>>& out) {
            auto rec = [&](auto& self, int idx, uint32_t used1d) -> void {
                if (idx == static_cast<int>(loc.size())) {
                    out.push_back(cur_tup);
                    return;
                }
                int sid = skel_ids[loc[idx]];
                const auto& opts = U.skels[sid].line_opts[l];
                // Iterate longest-first and prune dominated sub-rays when possible, or keep all maximal!
                for (int q = static_cast<int>(opts.size()) - 1; q >= 0; --q) {
                    uint32_t m1d = opts[q];
                    if ((m1d & used1d) == 0U) {
                        cur_tup[idx] = m1d;
                        self(self, idx + 1, used1d | m1d);
                    }
                }
            };
            rec(rec, 0, 0U);
            // Filter out non-maximal tuples (tuple t1 dominated by t2 if t1[q] subseteq t2[q] for all q)
            std::vector<std::array<uint32_t, 8>> maximal;
            for (const auto& t : out) {
                bool dom = false;
                for (const auto& kept : maximal) {
                    bool sub = true;
                    for (int q = 0; q < static_cast<int>(loc.size()); ++q) {
                        if (t[q] & ~kept[q]) { sub = false; break; }
                    }
                    if (sub) { dom = true; break; }
                }
                if (!dom) maximal.push_back(t);
            }
            out = std::move(maximal);
        };

        if (ka > 0) {
            gen_side(a_loc, A_skel, a_tuples);
            if (a_tuples.empty()) return false; // Same-part A cannot even pack disjointly on line l!
        }
        if (kb > 0) {
            gen_side(b_loc, B_skel, b_tuples);
            if (b_tuples.empty()) return false; // Same-part B cannot even pack disjointly on line l!
        }
        if (ka == 0 || kb == 0) {
            line_edge_sets[l] = {0ULL};
            continue;
        }

        // Collect all maximal 36-bit cross-part edge masks achievable on line l!
        std::vector<uint64_t> emasks;
        for (const auto& at : a_tuples) {
            for (const auto& bt : b_tuples) {
                uint64_t em = 0ULL;
                for (int ia = 0; ia < ka; ++ia) {
                    uint32_t ma = at[ia];
                    int ai = a_loc[ia];
                    for (int ib = 0; ib < kb; ++ib) {
                        if (ma & bt[ib]) {
                            int bj = b_loc[ib];
                            em |= (1ULL << (ai * n + bj));
                        }
                    }
                }
                emasks.push_back(em);
                global_possible |= em;
            }
        }
        std::sort(emasks.begin(), emasks.end(), [](uint64_t a, uint64_t b) {
            return __builtin_popcountll(a) > __builtin_popcountll(b);
        });
        emasks.erase(std::unique(emasks.begin(), emasks.end()), emasks.end());
        std::vector<uint64_t> max_em;
        for (uint64_t e : emasks) {
            bool dom = false;
            for (uint64_t k : max_em) if ((e & ~k) == 0ULL) { dom = true; break; }
            if (!dom) max_em.push_back(e);
        }
        line_edge_sets[l] = std::move(max_em);
    }

    if (global_possible != target_mask) return false;

    // Suffix union upper bound across the nlines lines!
    std::vector<uint64_t> suf(nlines + 1, 0ULL);
    for (int l = nlines - 1; l >= 0; --l) {
        uint64_t u = suf[l + 1];
        for (uint64_t e : line_edge_sets[l]) u |= e;
        suf[l] = u;
    }

    auto combine = [&](auto& self, int l, uint64_t cov) -> bool {
        if (cov == target_mask) return true;
        if ((cov | suf[l]) != target_mask) return false;
        if (l == nlines) return false;
        if (line_edge_sets[l].empty()) return self(self, l + 1, cov);
        for (uint64_t e : line_edge_sets[l]) {
            if (self(self, l + 1, cov | e)) return true;
        }
        return false;
    };
    return combine(combine, 0, 0ULL);
}

// Clique-cover packing bound using MANDATORY CORES (`core_edge_has`)!
// Since every realization of skeleton s contains Core(s), any set of skeletons sharing a Core unit edge e
// is 100% mutually exclusive!
static inline bool can_pack_k_cores(const SkelUniverse& U, const uint64_t* bits, int k_need,
                                    uint64_t* tmp) {
    if (k_need <= 0) return true;
    int rem_cnt = 0;
    for (int w = 0; w < U.W; ++w) {
        tmp[w] = bits[w];
        rem_cnt += __builtin_popcountll(tmp[w]);
    }
    if (rem_cnt < k_need) return false;
    if (k_need == 1) return true;

    for (int step = 0; step < k_need - 1; ++step) {
        int first_idx = -1;
        for (int w = 0; w < U.W; ++w) {
            if (tmp[w]) {
                first_idx = (w << 6) + __builtin_ctzll(tmp[w]);
                break;
            }
        }
        if (first_idx == -1) return false;

        int best_e = -1;
        int best_hit = 0;
        for (int e : U.skels[first_idx].core_edges) {
            int h = bitset_and_popcount(tmp, &U.core_edge_has[static_cast<size_t>(e) * U.W], U.W);
            if (h > best_hit) {
                best_hit = h;
                best_e = e;
            }
        }
        if (best_e == -1) break; // 0-bend skeleton has empty core; safe early stop!
        const uint64_t* eh = &U.core_edge_has[static_cast<size_t>(best_e) * U.W];
        rem_cnt = 0;
        for (int w = 0; w < U.W; ++w) {
            tmp[w] &= ~eh[w];
            rem_cnt += __builtin_popcountll(tmp[w]);
        }
        if ((step + 1) + rem_cnt < k_need) return false;
        if (rem_cnt == 0) return false;
    }
    return true;
}

bool solve_skel_rc(int m, int n, int r, int c, int threads, double timeout_s,
                   uint64_t& out_nodes, uint64_t& out_leaves, bool& out_timeout, double& out_sec) {
    auto t0 = std::chrono::steady_clock::now();
    const int min_len = std::min(m, n);
    const int rem_budget_rc = (4 * (m + n) - m * n) - (r + c);
    if (rem_budget_rc < 0) {
        out_nodes = 0; out_leaves = 0; out_timeout = false; out_sec = 0.0;
        return false;
    }

    SkelUniverse U = build_skel_universe(r, c, min_len, rem_budget_rc);
    const int S = U.S;
    const int W = U.W;
    const int nlines = r + c;
    const uint32_t all_rc_lines = (1U << nlines) - 1U;

    std::vector<uint64_t> aliveA_bits(W, 0ULL), aliveB_bits(W, 0ULL);
    for (int i = 0; i < S; ++i) {
        if (U.skels[i].max_pop >= n) aliveA_bits[i >> 6] |= (1ULL << (i & 63));
        if (U.skels[i].max_pop >= m) aliveB_bits[i >> 6] |= (1ULL << (i & 63));
    }

    // Rarest-line root partition when m == n (with center-line 180-rot pairing!)
    std::vector<int> starter_rep;
    std::vector<int> starter_rank(S, 1000000000);
    if (m == n && S > 0) {
        int best_l = 0, best_l_cnt = 1000000000;
        for (int l = 0; l < nlines; ++l) {
            int cnt = bitset_and_popcount(aliveA_bits.data(), &U.line_has[static_cast<size_t>(l) * W], W);
            bool is_center = ((l < r && (r % 2 == 1) && l == r / 2) ||
                              (l >= r && (c % 2 == 1) && (l - r) == c / 2));
            int eff = is_center ? (cnt + 1) / 2 : cnt;
            if (eff < best_l_cnt) { best_l_cnt = eff; best_l = l; }
        }
        bool center_sym = ((best_l < r && (r % 2 == 1) && best_l == r / 2) ||
                           (best_l >= r && (c % 2 == 1) && (best_l - r) == c / 2));
        for (int i = 0; i < S; ++i) {
            if (!((aliveA_bits[i >> 6] >> (i & 63)) & 1ULL)) continue;
            if (!((U.skels[i].line_mask >> best_l) & 1U)) continue;
            if (starter_rank[i] != 1000000000) continue;
            int sid = static_cast<int>(starter_rep.size());
            starter_rep.push_back(i);
            starter_rank[i] = sid;
            if (center_sym) {
                int r180 = U.rot180_skel[i];
                if (((U.skels[r180].line_mask >> best_l) & 1U) && starter_rank[r180] == 1000000000)
                    starter_rank[r180] = sid;
            }
        }
    } else {
        for (int i = 0; i < S; ++i) {
            if (!((aliveA_bits[i >> 6] >> (i & 63)) & 1ULL) || starter_rank[i] != 1000000000) continue;
            int sid = static_cast<int>(starter_rep.size());
            starter_rep.push_back(i);
            starter_rank[i] = sid;
            int r180 = U.rot180_skel[i];
            if (((aliveA_bits[r180 >> 6] >> (r180 & 63)) & 1ULL) && starter_rank[r180] == 1000000000)
                starter_rank[r180] = sid;
        }
    }
    const int num_starters = static_cast<int>(starter_rep.size());

    std::atomic<bool> found_sat{false};
    std::atomic<bool> timed_out{false};
    std::atomic<int> next_orb{0};
    std::atomic<uint64_t> total_nodes{0};
    std::atomic<uint64_t> total_leaves{0};

    auto worker = [&]() {
        uint64_t local_nodes = 0, local_leaves = 0;
        std::vector<uint64_t> tmp_pack(W);

        while (!found_sat.load(std::memory_order_relaxed) && !timed_out.load(std::memory_order_relaxed)) {
            int sid = next_orb.fetch_add(1, std::memory_order_relaxed);
            if (sid >= num_starters) break;

            if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= timeout_s) {
                timed_out.store(true, std::memory_order_relaxed);
                break;
            }

            int a0 = starter_rep[sid];
            int budget0 = rem_budget_rc - U.skels[a0].line_def;
            if (budget0 < 0) continue;

            std::vector<int> A_chosen = {a0};
            std::vector<int> B_chosen;
            A_chosen.reserve(m);
            B_chosen.reserve(n);

            std::vector<uint64_t> P0(W, 0ULL), T0(W, 0ULL);
            const uint64_t* dm0 = &U.core_disj[static_cast<size_t>(a0) * W];
            const uint64_t* hm0 = &U.reach_hit_cost[std::min(3, budget0)][static_cast<size_t>(a0) * W];
            const auto& def_mask0 = U.def_le[budget0];

            for (int i = 0; i < S; ++i) {
                const int w = (i >> 6), b = (i & 63);
                const uint64_t bit = (1ULL << b);
                if ((aliveA_bits[w] & bit) && starter_rank[i] >= sid && !(starter_rank[i] == sid && i <= a0)) {
                    if ((dm0[w] & bit) && (def_mask0[w] & bit)) P0[w] |= bit;
                }
                if (aliveB_bits[w] & bit) {
                    if (m == n && starter_rank[i] < sid) continue;
                    if ((hm0[w] & bit) && (def_mask0[w] & bit)) {
                        int min_dup = std::max(0, shared_lines_count_raw(nlines, U.line_unit_mask,
                                                                         U.skels[a0].core, U.skels[i].core) - 1);
                        if (U.skels[i].line_def + min_dup <= budget0) T0[w] |= bit;
                    }
                }
            }

            std::array<int, 20> a_line_cnt{}, b_line_cnt{};
            for (int l = 0; l < nlines; ++l) {
                if ((U.skels[a0].line_mask >> l) & 1U) a_line_cnt[l] = 1;
            }

            auto dfs = [&](auto& self, std::vector<uint64_t> P, std::vector<uint64_t> T,
                           Mask320 uA_core, Mask320 uB_core, int rem_budget, uint32_t cov_lines) -> bool {
                if ((++local_nodes & 1023ULL) == 0ULL) {
                    if (found_sat.load(std::memory_order_relaxed)) return false;
                    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() >= timeout_s) {
                        timed_out.store(true, std::memory_order_relaxed);
                        return false;
                    }
                }

                const int kA = static_cast<int>(A_chosen.size());
                const int kB = static_cast<int>(B_chosen.size());
                const int remA = m - kA;
                const int remB = n - kB;

                if (remA == 0 && remB == 0) {
                    ++local_leaves;
                    if (verify_leaf_1d_exact(U, m, n, A_chosen, B_chosen)) {
                        found_sat.store(true, std::memory_order_relaxed);
                        return true;
                    }
                    return false;
                }

                // Compute exact trimmed reaches for A_chosen and B_chosen!
                std::array<Mask320, 8> trimA{}, trimB{};
                for (int i = 0; i < kA; ++i) {
                    Mask320 other{{0, 0, 0, 0, 0}};
                    for (int q = 0; q < kA; ++q) if (q != i) other = bit_or(other, U.skels[A_chosen[q]].core);
                    if (!compute_trimmed_reach(U, A_chosen[i], other, n, trimA[i])) return false;
                }
                for (int j = 0; j < kB; ++j) {
                    Mask320 other{{0, 0, 0, 0, 0}};
                    for (int q = 0; q < kB; ++q) if (q != j) other = bit_or(other, U.skels[B_chosen[q]].core);
                    if (!compute_trimmed_reach(U, B_chosen[j], other, m, trimB[j])) return false;
                }
                // Check every already-chosen pair (A_chosen[i], B_chosen[j]) STILL intersects under trimmed reaches!
                for (int i = 0; i < kA; ++i) {
                    for (int j = 0; j < kB; ++j) {
                        if (!intersects(trimA[i], trimB[j])) return false;
                    }
                }

                // Filter P and T using trimmed reaches, core disjointness, and budget!
                const auto& dmask = U.def_le[rem_budget];
                int cntP = 0, cntT = 0;
                Mask320 unionP_reach{{0, 0, 0, 0, 0}}, unionT_reach{{0, 0, 0, 0, 0}};
                uint32_t linesP = 0, linesT = 0;

                if (remB > 0) {
                    for (int w = 0; w < W; ++w) {
                        uint64_t x = T[w] & dmask[w];
                        uint64_t keep = 0ULL;
                        while (x) {
                            int b = __builtin_ctzll(x);
                            int b_idx = (w << 6) + b;
                            x &= (x - 1);
                            Mask320 trB;
                            if (!compute_trimmed_reach(U, b_idx, uB_core, m, trB)) continue;
                            bool ok = true;
                            int cost = U.skels[b_idx].line_def;
                            for (int i = 0; i < kA; ++i) {
                                if (!intersects(trimA[i], trB)) { ok = false; break; }
                                cost += std::max(0, shared_lines_count_raw(nlines, U.line_unit_mask,
                                                                           U.skels[A_chosen[i]].core,
                                                                           U.skels[b_idx].core) - 1);
                                if (cost > rem_budget) { ok = false; break; }
                            }
                            if (!ok) continue;
                            keep |= (1ULL << b);
                            unionT_reach = bit_or(unionT_reach, trB);
                            linesT |= U.skels[b_idx].line_mask;
                            ++cntT;
                        }
                        T[w] = keep;
                    }
                    if (cntT < remB) return false;
                    for (int i = 0; i < kA; ++i) {
                        if (popcount320(bit_and(bit_andnot(trimA[i], uB_core), unionT_reach)) < remB)
                            return false;
                    }
                }

                if (remA > 0) {
                    for (int w = 0; w < W; ++w) {
                        uint64_t x = P[w] & dmask[w];
                        uint64_t keep = 0ULL;
                        while (x) {
                            int b = __builtin_ctzll(x);
                            int a_idx = (w << 6) + b;
                            x &= (x - 1);
                            Mask320 trA;
                            if (!compute_trimmed_reach(U, a_idx, uA_core, n, trA)) continue;
                            if (remB > 0 && popcount320(bit_and(bit_andnot(trA, uB_core), unionT_reach)) < remB)
                                continue;
                            bool ok = true;
                            int cost = U.skels[a_idx].line_def;
                            for (int j = 0; j < kB; ++j) {
                                if (!intersects(trA, trimB[j])) { ok = false; break; }
                                cost += std::max(0, shared_lines_count_raw(nlines, U.line_unit_mask,
                                                                           U.skels[a_idx].core,
                                                                           U.skels[B_chosen[j]].core) - 1);
                                if (cost > rem_budget) { ok = false; break; }
                            }
                            if (!ok) continue;
                            keep |= (1ULL << b);
                            unionP_reach = bit_or(unionP_reach, trA);
                            linesP |= U.skels[a_idx].line_mask;
                            ++cntP;
                        }
                        P[w] = keep;
                    }
                    if (cntP < remA) return false;
                    for (int j = 0; j < kB; ++j) {
                        if (popcount320(bit_and(bit_andnot(trimB[j], uA_core), unionP_reach)) < remA)
                            return false;
                    }
                }

                if ((cov_lines | linesP | linesT) != all_rc_lines) return false;
                if (remA > 0 && remB > 0 && popcount320(bit_and(unionP_reach, unionT_reach)) < remA * remB)
                    return false;

                // Tight Row/Col Incidence Sum & Caterpillar Capacity Check (in 8-word bitset space = 50 ns!)
                int total_line_cap = 0;
                int sum_aH_cur = 0, sum_aH_add = 0, sum_bH_cur = 0, sum_bH_add = 0;
                int sum_aV_cur = 0, sum_aV_add = 0, sum_bV_cur = 0, sum_bV_add = 0;
                for (int l = 0; l < nlines; ++l) {
                    int addA = remA > 0 ? std::min(remA, bitset_and_popcount(P.data(), &U.line_has[static_cast<size_t>(l) * W], W)) : 0;
                    int addB = remB > 0 ? std::min(remB, bitset_and_popcount(T.data(), &U.line_has[static_cast<size_t>(l) * W], W)) : 0;
                    int amax = a_line_cnt[l] + addA;
                    int bmax = b_line_cnt[l] + addB;
                    if (amax + bmax == 0) return false;
                    if (amax > 0 && bmax > 0) total_line_cap += std::min(amax + bmax - 1, amax * bmax);
                    if (l < r) {
                        sum_aH_cur += a_line_cnt[l]; sum_aH_add += addA;
                        sum_bH_cur += b_line_cnt[l]; sum_bH_add += addB;
                    } else {
                        sum_aV_cur += a_line_cnt[l]; sum_aV_add += addA;
                        sum_bV_cur += b_line_cnt[l]; sum_bV_add += addB;
                    }
                }
                if (total_line_cap < m * n) return false;
                int max_eh_sum = std::max(0, sum_aH_cur + std::min(2 * remA, sum_aH_add) +
                                             sum_bH_cur + std::min(2 * remB, sum_bH_add) - r);
                int max_ev_sum = std::max(0, sum_aV_cur + std::min(2 * remA, sum_aV_add) +
                                             sum_bV_cur + std::min(2 * remB, sum_bV_add) - c);
                if (max_eh_sum + max_ev_sum < m * n) return false;

                // Core Clique-Cover Packing Bound!
                if (remA >= 2 && !can_pack_k_cores(U, P.data(), remA, tmp_pack.data())) return false;
                if (remB >= 2 && !can_pack_k_cores(U, T.data(), remB, tmp_pack.data())) return false;

                // Pigeonhole Edge-Cover MRV Pivot Selection using Trimmed Reaches & MaxReach_edge_has!
                // Note: Any b in T that intersects `trimA[i]` at some unit edge MUST have its `MaxReach(b)`
                // cover one of the `L` unit edges of `avail = (trimA[i] \ uB_core) & unionT_reach`!
                // Wait: could b intersect `trimA[i]` at an edge inside `uB_core`?
                // NO! Because `b` in B_rest MUST be unit-edge-disjoint from `uB_core` (every realization of
                // B_chosen contains `uB_core`!), so `b` CANNOT cover ANY unit edge in `uB_core`!
                // Therefore, the `remB` pairwise-disjoint realizations of B_rest MUST hit `trimA[i]` at
                // `remB` PAIRWISE DISTINCT UNIT EDGES OUTSIDE `uB_core`, so Pigeonhole Subset S* of size
                // `L - remB + 1` on `avail = (trimA[i] \ uB_core) & unionT_reach` is 100% SOUND ON SKELETONS!!
                bool allow_T = (remB > 0) && !(remA > 0 && kB - kA >= 2);
                bool allow_P = (remA > 0) && !(remB > 0 && kA - kB >= 2);

                bool branch_on_T = true;
                std::vector<uint64_t> best_cands_bits(W, 0ULL);
                int best_cands_sz = 1000000000;

                if (allow_T) {
                    for (int i = 0; i < kA; ++i) {
                        Mask320 avail = bit_and(bit_andnot(trimA[i], uB_core), unionT_reach);
                        int L = popcount320(avail);
                        if (L < remB) return false;
                        int subset_sz = L - remB + 1;

                        std::pair<int, int> edegs[128];
                        int ne = 0;
                        for (int w = 0; w < 5; ++w) {
                            uint64_t x = avail.w[w];
                            while (x) {
                                int bit = (w << 6) + __builtin_ctzll(x);
                                int deg = bitset_and_popcount(T.data(), &U.maxreach_edge_has[static_cast<size_t>(bit) * W], W);
                                edegs[ne++] = {deg, bit};
                                x &= (x - 1);
                            }
                        }
                        std::sort(edegs, edegs + ne);
                        std::vector<uint64_t> cbits(W, 0ULL);
                        for (int q = 0; q < subset_sz; ++q) {
                            const uint64_t* eh = &U.maxreach_edge_has[static_cast<size_t>(edegs[q].second) * W];
                            for (int w = 0; w < W; ++w) cbits[w] |= (T[w] & eh[w]);
                        }
                        int csz = bitset_popcount(cbits.data(), W);
                        if (csz == 0) return false;
                        if (csz < best_cands_sz) {
                            best_cands_sz = csz;
                            best_cands_bits = std::move(cbits);
                            branch_on_T = true;
                            if (best_cands_sz <= 1) break;
                        }
                    }
                }

                if (allow_P && best_cands_sz > 1) {
                    for (int j = 0; j < kB; ++j) {
                        Mask320 avail = bit_and(bit_andnot(trimB[j], uA_core), unionP_reach);
                        int L = popcount320(avail);
                        if (L < remA) return false;
                        int subset_sz = L - remA + 1;

                        std::pair<int, int> edegs[128];
                        int ne = 0;
                        for (int w = 0; w < 5; ++w) {
                            uint64_t x = avail.w[w];
                            while (x) {
                                int bit = (w << 6) + __builtin_ctzll(x);
                                int deg = bitset_and_popcount(P.data(), &U.maxreach_edge_has[static_cast<size_t>(bit) * W], W);
                                edegs[ne++] = {deg, bit};
                                x &= (x - 1);
                            }
                        }
                        std::sort(edegs, edegs + ne);
                        std::vector<uint64_t> cbits(W, 0ULL);
                        for (int q = 0; q < subset_sz; ++q) {
                            const uint64_t* eh = &U.maxreach_edge_has[static_cast<size_t>(edegs[q].second) * W];
                            for (int w = 0; w < W; ++w) cbits[w] |= (P[w] & eh[w]);
                        }
                        int csz = bitset_popcount(cbits.data(), W);
                        if (csz == 0) return false;
                        if (csz < best_cands_sz) {
                            best_cands_sz = csz;
                            best_cands_bits = std::move(cbits);
                            branch_on_T = false;
                            if (best_cands_sz <= 1) break;
                        }
                    }
                }

                if (branch_on_T) {
                    int remT_pool = cntT;
                    for (int w = 0; w < W; ++w) {
                        uint64_t x = best_cands_bits[w];
                        while (x) {
                            int bit = __builtin_ctzll(x);
                            int c_pick = (w << 6) + bit;
                            x &= (x - 1);

                            if (T[w] & (1ULL << bit)) {
                                T[w] &= ~(1ULL << bit);
                                --remT_pool;
                            }

                            int cost = U.skels[c_pick].line_def;
                            for (int a_idx : A_chosen) {
                                cost += std::max(0, shared_lines_count_raw(nlines, U.line_unit_mask,
                                                                           U.skels[a_idx].core,
                                                                           U.skels[c_pick].core) - 1);
                            }
                            if (cost > rem_budget) {
                                if (remT_pool < remB) return false;
                                continue;
                            }
                            const int nbudget = rem_budget - cost;

                            std::vector<uint64_t> nT(W);
                            const uint64_t* dm = &U.core_disj[static_cast<size_t>(c_pick) * W];
                            const auto& ndmask = U.def_le[nbudget];
                            int nT_cnt = 0;
                            for (int q = 0; q < W; ++q) {
                                nT[q] = T[q] & dm[q] & ndmask[q];
                                nT_cnt += __builtin_popcountll(nT[q]);
                            }
                            if (nT_cnt < remB - 1) {
                                if (remT_pool < remB) return false;
                                continue;
                            }

                            std::vector<uint64_t> nP(W);
                            const uint64_t* hm = &U.reach_hit_cost[std::min(3, nbudget)][static_cast<size_t>(c_pick) * W];
                            int nP_cnt = 0;
                            for (int q = 0; q < W; ++q) {
                                nP[q] = P[q] & hm[q] & ndmask[q];
                                nP_cnt += __builtin_popcountll(nP[q]);
                            }
                            if (nP_cnt < remA) {
                                if (remT_pool < remB) return false;
                                continue;
                            }

                            B_chosen.push_back(c_pick);
                            uint32_t lm_pick = U.skels[c_pick].line_mask;
                            for (int l = 0; l < nlines; ++l) if ((lm_pick >> l) & 1U) ++b_line_cnt[l];

                            bool ok = self(self, std::move(nP), std::move(nT),
                                           uA_core, bit_or(uB_core, U.skels[c_pick].core),
                                           nbudget, cov_lines | lm_pick);

                            for (int l = 0; l < nlines; ++l) if ((lm_pick >> l) & 1U) --b_line_cnt[l];
                            B_chosen.pop_back();
                            if (ok) return true;

                            if (found_sat.load(std::memory_order_relaxed) || timed_out.load(std::memory_order_relaxed))
                                return false;
                            if (remT_pool < remB) return false;
                        }
                    }
                } else {
                    int remP_pool = cntP;
                    for (int w = 0; w < W; ++w) {
                        uint64_t x = best_cands_bits[w];
                        while (x) {
                            int bit = __builtin_ctzll(x);
                            int c_pick = (w << 6) + bit;
                            x &= (x - 1);

                            if (P[w] & (1ULL << bit)) {
                                P[w] &= ~(1ULL << bit);
                                --remP_pool;
                            }

                            int cost = U.skels[c_pick].line_def;
                            for (int b_idx : B_chosen) {
                                cost += std::max(0, shared_lines_count_raw(nlines, U.line_unit_mask,
                                                                           U.skels[c_pick].core,
                                                                           U.skels[b_idx].core) - 1);
                            }
                            if (cost > rem_budget) {
                                if (remP_pool < remA) return false;
                                continue;
                            }
                            const int nbudget = rem_budget - cost;

                            std::vector<uint64_t> nP(W);
                            const uint64_t* dm = &U.core_disj[static_cast<size_t>(c_pick) * W];
                            const auto& ndmask = U.def_le[nbudget];
                            int nP_cnt = 0;
                            for (int q = 0; q < W; ++q) {
                                nP[q] = P[q] & dm[q] & ndmask[q];
                                nP_cnt += __builtin_popcountll(nP[q]);
                            }
                            if (nP_cnt < remA - 1) {
                                if (remP_pool < remA) return false;
                                continue;
                            }

                            std::vector<uint64_t> nT(W);
                            const uint64_t* hm = &U.reach_hit_cost[std::min(3, nbudget)][static_cast<size_t>(c_pick) * W];
                            int nT_cnt = 0;
                            for (int q = 0; q < W; ++q) {
                                nT[q] = T[q] & hm[q] & ndmask[q];
                                nT_cnt += __builtin_popcountll(nT[q]);
                            }
                            if (nT_cnt < remB) {
                                if (remP_pool < remA) return false;
                                continue;
                            }

                            A_chosen.push_back(c_pick);
                            uint32_t lm_pick = U.skels[c_pick].line_mask;
                            for (int l = 0; l < nlines; ++l) if ((lm_pick >> l) & 1U) ++a_line_cnt[l];

                            bool ok = self(self, std::move(nP), std::move(nT),
                                           bit_or(uA_core, U.skels[c_pick].core), uB_core,
                                           nbudget, cov_lines | lm_pick);

                            for (int l = 0; l < nlines; ++l) if ((lm_pick >> l) & 1U) --a_line_cnt[l];
                            A_chosen.pop_back();
                            if (ok) return true;

                            if (found_sat.load(std::memory_order_relaxed) || timed_out.load(std::memory_order_relaxed))
                                return false;
                            if (remP_pool < remA) return false;
                        }
                    }
                }
                return false;
            };

            dfs(dfs, std::move(P0), std::move(T0), U.skels[a0].core, Mask320{{0, 0, 0, 0, 0}},
                budget0, U.skels[a0].line_mask);
        }
        total_nodes.fetch_add(local_nodes, std::memory_order_relaxed);
        total_leaves.fetch_add(local_leaves, std::memory_order_relaxed);
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();

    out_sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    out_nodes = total_nodes.load();
    out_leaves = total_leaves.load();
    out_timeout = timed_out.load();
    std::printf("  (r=%2d, c=%2d) |Skel|=%4d <-> |U*|=%5d [BIJECTION OK], starters=%3d, budget=%2d -> %s in %.4fs (nodes=%llu, leaves=%llu)\n",
                r, c, S, U.raw_N, num_starters, rem_budget_rc,
                out_timeout ? "TIMEOUT" : (found_sat.load() ? "SAT" : "UNSAT"),
                out_sec, static_cast<unsigned long long>(out_nodes),
                static_cast<unsigned long long>(out_leaves));
    std::fflush(stdout);
    return found_sat.load();
}

int main(int argc, char** argv) {
    bool quick = (argc >= 2 && std::strcmp(argv[1], "--quick-verify") == 0);
    uint64_t nd = 0, lv = 0; bool to = false; double sc = 0;

    if (quick) {
        std::printf("=== Engine 1 Quick Active Verification ===\n");
        bool s1 = solve_skel_rc(4, 6, 5, 5, 20, 30.0, nd, lv, to, sc);
        if (!s1 || to) return 1;
        bool s2 = solve_skel_rc(5, 5, 6, 5, 20, 30.0, nd, lv, to, sc);
        if (!s2 || to) return 1;
        bool s3 = solve_skel_rc(5, 6, 6, 6, 20, 30.0, nd, lv, to, sc);
        if (!s3 || to) return 1;
        // Verify representative K_{6,6} topologies across budget levels (4, 2, 0) are UNSAT
        for (auto [r, c] : std::vector<std::pair<int, int>>{{4, 4}, {6, 4}, {8, 4}, {10, 2}}) {
            bool u = solve_skel_rc(6, 6, r, c, 20, 30.0, nd, lv, to, sc);
            if (u || to) return 1;
        }
        std::printf("ENGINE1_QUICK_VERIFY_OK\n");
        return 0;
    }

    std::printf("=== Positive Controls (with Runtime Cartesian Bijection Verification!) ===\n");
    if (!solve_skel_rc(4, 6, 5, 5, 20, 30.0, nd, lv, to, sc) || to) return 1;
    if (!solve_skel_rc(5, 5, 6, 5, 20, 30.0, nd, lv, to, sc) || to) return 1;
    if (!solve_skel_rc(5, 6, 6, 6, 20, 30.0, nd, lv, to, sc) || to) return 1;

    std::printf("\n=== Complete K_{6,6} Skeleton-1D Scan (All 25 Universal (r, c) Topologies on Z^2!) ===\n");
    auto t_all = std::chrono::steady_clock::now();
    std::vector<std::pair<int, int>> pairs;
    for (int sum = 4; sum <= 12; ++sum) {
        for (int c = 2; c <= sum / 2; ++c) {
            int r = sum - c;
            int max_eh = std::min(24 - r, 11 * r);
            int max_ev = std::min(24 - c, 11 * c);
            if (max_eh + max_ev >= 36) pairs.push_back({r, c});
        }
    }

    uint64_t grand_nodes = 0, grand_leaves = 0;
    int sat_cnt = 0, to_cnt = 0;
    for (auto [r, c] : pairs) {
        bool sat = solve_skel_rc(6, 6, r, c, 20, 180.0, nd, lv, to, sc);
        grand_nodes += nd;
        grand_leaves += lv;
        if (sat) ++sat_cnt;
        if (to) ++to_cnt;
    }
    double el_all = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_all).count();
    std::printf("\n=== SUMMARY: pairs=%zu, SAT=%d, TIMEOUT=%d, total_nodes=%llu, total_leaves=%llu, elapsed=%.3fs ===\n",
                pairs.size(), sat_cnt, to_cnt,
                static_cast<unsigned long long>(grand_nodes),
                static_cast<unsigned long long>(grand_leaves), el_all);
    return 0;
}
