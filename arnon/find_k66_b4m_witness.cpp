// find_k66_b4m_witness.cpp
// Finds a clean explicit B_4^m-EPG witness for K_{6,6} (<= 4 monotone bends = <= 5 segments:
// HVHVH or VHVHV) on a small grid {1..G}^2 to establish b^m(K_{6,6}) == 4 (matching K_{6,6} notin B_3^m).

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <mutex>
#include <random>
#include <thread>
#include <unordered_map>
#include <vector>

struct Mask256 {
    uint64_t w[4];
    bool operator==(const Mask256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool empty() const { return (w[0] | w[1] | w[2] | w[3]) == 0ULL; }
    void set_bit(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
};

struct Mask256Hasher {
    size_t operator()(const Mask256& m) const noexcept {
        uint64_t h = m.w[0] ^ (m.w[1] * 0x9e3779b97f4a7c15ULL) ^
                     (m.w[2] * 0xbf58476d1ce4e5b9ULL) ^ (m.w[3] * 0x94d049bb133111ebULL);
        return static_cast<size_t>(h ^ (h >> 29));
    }
};

static inline bool intersects(const Mask256& a, const Mask256& b) {
    return ((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) |
            (a.w[2] & b.w[2]) | (a.w[3] & b.w[3])) != 0ULL;
}

static inline Mask256 bit_or(const Mask256& a, const Mask256& b) {
    return Mask256{{a.w[0] | b.w[0], a.w[1] | b.w[1], a.w[2] | b.w[2], a.w[3] | b.w[3]}};
}

struct B4mPath {
    int ori; // 1 = HVHVH ([x0,x1]@y0, [y0,y1]@x1, [x1,x2]@y1, [y1,y2]@x2, [x2,x3]@y2)
             // 0 = VHVHV ([y0,y1]@x0, [x0,x1]@y1, [y1,y2]@x1, [x1,x2]@y2, [y2,y3]@x2)
    int c0, c1, c2, c3; // 4 coords along primary axis
    int d0, d1, d2;     // 3 coords along secondary axis
};

int main() {
    const int G = 9; // {1..9}^2 has 2*9*8 = 144 unit edges
    const int n_hedges = G * (G - 1);
    auto h_bit = [&](int y, int x) { return (y - 1) * (G - 1) + (x - 1); };
    auto v_bit = [&](int x, int y) { return n_hedges + (x - 1) * (G - 1) + (y - 1); };

    std::unordered_map<Mask256, B4mPath, Mask256Hasher> table;
    // ori = 1: HVHVH: x0<=x1<=x2<=x3, y0<=y1<=y2
    for (int x0 = 1; x0 <= G; ++x0)
        for (int x1 = x0; x1 <= G; ++x1)
            for (int x2 = x1; x2 <= G; ++x2)
                for (int x3 = x2; x3 <= G; ++x3)
                    for (int y0 = 1; y0 <= G; ++y0)
                        for (int y1 = y0; y1 <= G; ++y1)
                            for (int y2 = y1; y2 <= G; ++y2) {
                                Mask256 m{{0, 0, 0, 0}};
                                for (int x = x0; x < x1; ++x) m.set_bit(h_bit(y0, x));
                                for (int y = y0; y < y1; ++y) m.set_bit(v_bit(x1, y));
                                for (int x = x1; x < x2; ++x) m.set_bit(h_bit(y1, x));
                                for (int y = y1; y < y2; ++y) m.set_bit(v_bit(x2, y));
                                for (int x = x2; x < x3; ++x) m.set_bit(h_bit(y2, x));
                                if (!m.empty()) table.emplace(m, B4mPath{1, x0, x1, x2, x3, y0, y1, y2});
                            }
    // ori = 0: VHVHV: y0<=y1<=y2<=y3, x0<=x1<=x2
    for (int y0 = 1; y0 <= G; ++y0)
        for (int y1 = y0; y1 <= G; ++y1)
            for (int y2 = y1; y2 <= G; ++y2)
                for (int y3 = y2; y3 <= G; ++y3)
                    for (int x0 = 1; x0 <= G; ++x0)
                        for (int x1 = x0; x1 <= G; ++x1)
                            for (int x2 = x1; x2 <= G; ++x2) {
                                Mask256 m{{0, 0, 0, 0}};
                                for (int y = y0; y < y1; ++y) m.set_bit(v_bit(x0, y));
                                for (int x = x0; x < x1; ++x) m.set_bit(h_bit(y1, x));
                                for (int y = y1; y < y2; ++y) m.set_bit(v_bit(x1, y));
                                for (int x = x1; x < x2; ++x) m.set_bit(h_bit(y2, x));
                                for (int y = y2; y < y3; ++y) m.set_bit(v_bit(x2, y));
                                if (!m.empty()) table.emplace(m, B4mPath{0, y0, y1, y2, y3, x0, x1, x2});
                            }

    std::vector<Mask256> masks;
    std::vector<B4mPath> wits;
    for (const auto& kv : table) { masks.push_back(kv.first); wits.push_back(kv.second); }
    const int N = static_cast<int>(masks.size());
    const int total_edges = 2 * n_hedges;
    std::vector<std::vector<int>> edge_to_m(total_edges);
    for (int i = 0; i < N; ++i) {
        for (int b = 0; b < total_edges; ++b) {
            if ((masks[i].w[b >> 6] >> (b & 63)) & 1ULL) edge_to_m[b].push_back(i);
        }
    }
    std::printf("B_4^m universe on {1..%d}^2: %d staircases\n", G, N);

    std::atomic<bool> found{false};
    std::mutex mtx;
    std::vector<int> winA, winB;
    int best_sc = 0;
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0xabcdef0123456789ULL + tid * 9973ULL);
        std::uniform_int_distribution<int> uni(0, N - 1);
        std::uniform_real_distribution<double> u01(0.0, 1.0);
        std::vector<int> A(6), B(6);
        auto init = [&](std::vector<int>& V) {
            Mask256 u{{0, 0, 0, 0}};
            for (int i = 0; i < 6; ++i) {
                for (int t = 0; t < 400; ++t) {
                    int c = uni(rng);
                    if (!intersects(u, masks[c])) { V[i] = c; u = bit_or(u, masks[c]); break; }
                    if (t == 399) { u = Mask256{{0,0,0,0}}; i = -1; }
                }
            }
        };
        init(A); init(B);
        auto score = [&]() {
            int s = 0;
            for (int i = 0; i < 6; ++i) for (int j = 0; j < 6; ++j) if (intersects(masks[A[i]], masks[B[j]])) ++s;
            return s;
        };
        int cur = score(), stag = 0;
        uint64_t it = 0;
        double temp = 0.8;
        while (!found.load(std::memory_order_relaxed)) {
            if ((++it & 4095ULL) == 0ULL) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= 10.0) break;
                temp = 0.8 * (1.0 - el / 10.0) + 0.1;
            }
            bool mA = (it & 1ULL);
            int slot = rng() % 6;
            if (mA) {
                Mask256 oth{{0,0,0,0}};
                for (int i = 0; i < 6; ++i) if (i != slot) oth = bit_or(oth, masks[A[i]]);
                int miss = -1;
                for (int j = 0; j < 6; ++j) if (!intersects(masks[A[slot]], masks[B[j]])) { miss = j; break; }
                int cand = -1;
                if (miss != -1 && (rng() & 3ULL)) {
                    int bits[64], nb = 0;
                    for (int w = 0; w < 4; ++w) {
                        uint64_t x = masks[B[miss]].w[w];
                        while (x && nb < 64) { bits[nb++] = (w << 6) + __builtin_ctzll(x); x &= (x - 1); }
                    }
                    if (nb) {
                        const auto& bk = edge_to_m[bits[rng() % nb]];
                        for (int t = 0; t < 12; ++t) {
                            int c = bk[rng() % bk.size()];
                            if (!intersects(oth, masks[c])) { cand = c; break; }
                        }
                    }
                }
                if (cand == -1) {
                    for (int t = 0; t < 20; ++t) { int c = uni(rng); if (!intersects(oth, masks[c])) { cand = c; break; } }
                }
                if (cand == -1) continue;
                int od = 0, nd = 0;
                for (int j = 0; j < 6; ++j) {
                    if (intersects(masks[A[slot]], masks[B[j]])) ++od;
                    if (intersects(masks[cand], masks[B[j]])) ++nd;
                }
                if (nd >= od || u01(rng) < std::exp((nd - od) / temp)) {
                    A[slot] = cand; cur += (nd - od); if (nd > od) stag = 0;
                }
            } else {
                Mask256 oth{{0,0,0,0}};
                for (int j = 0; j < 6; ++j) if (j != slot) oth = bit_or(oth, masks[B[j]]);
                int miss = -1;
                for (int i = 0; i < 6; ++i) if (!intersects(masks[A[i]], masks[B[slot]])) { miss = i; break; }
                int cand = -1;
                if (miss != -1 && (rng() & 3ULL)) {
                    int bits[64], nb = 0;
                    for (int w = 0; w < 4; ++w) {
                        uint64_t x = masks[A[miss]].w[w];
                        while (x && nb < 64) { bits[nb++] = (w << 6) + __builtin_ctzll(x); x &= (x - 1); }
                    }
                    if (nb) {
                        const auto& bk = edge_to_m[bits[rng() % nb]];
                        for (int t = 0; t < 12; ++t) {
                            int c = bk[rng() % bk.size()];
                            if (!intersects(oth, masks[c])) { cand = c; break; }
                        }
                    }
                }
                if (cand == -1) {
                    for (int t = 0; t < 20; ++t) { int c = uni(rng); if (!intersects(oth, masks[c])) { cand = c; break; } }
                }
                if (cand == -1) continue;
                int od = 0, nd = 0;
                for (int i = 0; i < 6; ++i) {
                    if (intersects(masks[A[i]], masks[B[slot]])) ++od;
                    if (intersects(masks[A[i]], masks[cand])) ++nd;
                }
                if (nd >= od || u01(rng) < std::exp((nd - od) / temp)) {
                    B[slot] = cand; cur += (nd - od); if (nd > od) stag = 0;
                }
            }
            if (cur > best_sc) {
                std::lock_guard<std::mutex> lk(mtx);
                if (cur > best_sc) {
                    best_sc = cur; winA = A; winB = B;
                    if (cur == 36) { found.store(true); break; }
                }
            }
            if (++stag > 200000) { init(A); init(B); cur = score(); stag = 0; }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < 20; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();

    std::printf("Best B_4^m edges for K_{6,6} on {1..%d}^2: %d / 36\n", G, best_sc);
    if (best_sc == 36) {
        for (int i = 0; i < 6; ++i) {
            const auto& w = wits[winA[i]];
            std::printf("  A[%d]: ori=%d c=(%d,%d,%d,%d) d=(%d,%d,%d)\n", i, w.ori, w.c0, w.c1, w.c2, w.c3, w.d0, w.d1, w.d2);
        }
        for (int j = 0; j < 6; ++j) {
            const auto& w = wits[winB[j]];
            std::printf("  B[%d]: ori=%d c=(%d,%d,%d,%d) d=(%d,%d,%d)\n", j, w.ori, w.c0, w.c1, w.c2, w.c3, w.d0, w.d1, w.d2);
        }
    }
    return 0;
}
