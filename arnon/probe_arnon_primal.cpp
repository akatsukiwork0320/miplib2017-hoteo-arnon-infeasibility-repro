// probe_arnon_primal.cpp
// Fast mask-universe census and multi-threaded primal tabu/simulated-annealing probe
// for B_3^m-EPG representations of K_{m,n} on {1..G}^2 (G=11 is neos-3355323-arnon when m=6, n=6).

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <numeric>
#include <random>
#include <thread>
#include <unordered_map>
#include <vector>

struct Mask256 {
    uint64_t w[4];
    bool operator==(const Mask256& o) const {
        return w[0] == o.w[0] && w[1] == o.w[1] && w[2] == o.w[2] && w[3] == o.w[3];
    }
    bool empty() const {
        return (w[0] | w[1] | w[2] | w[3]) == 0ULL;
    }
    void set_bit(int b) {
        w[b >> 6] |= (1ULL << (b & 63));
    }
};

struct MaskHasher {
    size_t operator()(const Mask256& m) const noexcept {
        uint64_t h = m.w[0] ^ (m.w[1] * 0x9e3779b97f4a7c15ULL) ^
                     (m.w[2] * 0xbf58476d1ce4e5b9ULL) ^ (m.w[3] * 0x94d049bb133111ebULL);
        h ^= (h >> 30);
        h *= 0xbf58476d1ce4e5b9ULL;
        h ^= (h >> 27);
        return static_cast<size_t>(h);
    }
};

static inline bool intersects(const Mask256& a, const Mask256& b) {
    return ((a.w[0] & b.w[0]) | (a.w[1] & b.w[1]) |
            (a.w[2] & b.w[2]) | (a.w[3] & b.w[3])) != 0ULL;
}

static inline Mask256 bit_or(const Mask256& a, const Mask256& b) {
    return Mask256{{a.w[0] | b.w[0], a.w[1] | b.w[1], a.w[2] | b.w[2], a.w[3] | b.w[3]}};
}

struct PathWitness {
    int ori; // 1 = HVHV (x5=x3), 0 = VHVH (x0=x1)
    int x0, x1, x3, x5;
    int y0, y2, y4;
};

struct Universe {
    int G;
    std::vector<Mask256> masks;
    std::vector<PathWitness> witnesses;
    std::vector<std::vector<int>> edge_to_masks;
};

Universe build_universe(int G) {
    Universe U;
    U.G = G;
    const int n_hedges = G * (G - 1);
    const int total_edges = 2 * n_hedges;
    std::unordered_map<Mask256, PathWitness, MaskHasher> table;
    table.reserve(200000);

    auto h_bit = [&](int y, int x) {
        // y in [1..G], x in [1..G-1] covers [x, x+1] at row y
        return (y - 1) * (G - 1) + (x - 1);
    };
    auto v_bit = [&](int x, int y) {
        // x in [1..G], y in [1..G-1] covers [y, y+1] at col x
        return n_hedges + (x - 1) * (G - 1) + (y - 1);
    };

    // ori = 1: HVHV: H1 [x0,x1]@y0, V1 [y0,y2]@x1, H2 [x1,x3]@y2, V2 [y2,y4]@x3 (x5=x3)
    for (int x0 = 1; x0 <= G; ++x0) {
        for (int x1 = x0; x1 <= G; ++x1) {
            for (int x3 = x1; x3 <= G; ++x3) {
                for (int y0 = 1; y0 <= G; ++y0) {
                    for (int y2 = y0; y2 <= G; ++y2) {
                        for (int y4 = y2; y4 <= G; ++y4) {
                            Mask256 m{{0, 0, 0, 0}};
                            for (int x = x0; x < x1; ++x) m.set_bit(h_bit(y0, x));
                            for (int y = y0; y < y2; ++y) m.set_bit(v_bit(x1, y));
                            for (int x = x1; x < x3; ++x) m.set_bit(h_bit(y2, x));
                            for (int y = y2; y < y4; ++y) m.set_bit(v_bit(x3, y));
                            if (!m.empty()) {
                                table.emplace(m, PathWitness{1, x0, x1, x3, x3, y0, y2, y4});
                            }
                        }
                    }
                }
            }
        }
    }

    // ori = 0: VHVH: V1 [y0,y2]@x1, H2 [x1,x3]@y2, V2 [y2,y4]@x3, H3 [x3,x5]@y4 (x0=x1)
    for (int x1 = 1; x1 <= G; ++x1) {
        for (int x3 = x1; x3 <= G; ++x3) {
            for (int x5 = x3; x5 <= G; ++x5) {
                for (int y0 = 1; y0 <= G; ++y0) {
                    for (int y2 = y0; y2 <= G; ++y2) {
                        for (int y4 = y2; y4 <= G; ++y4) {
                            Mask256 m{{0, 0, 0, 0}};
                            for (int y = y0; y < y2; ++y) m.set_bit(v_bit(x1, y));
                            for (int x = x1; x < x3; ++x) m.set_bit(h_bit(y2, x));
                            for (int y = y2; y < y4; ++y) m.set_bit(v_bit(x3, y));
                            for (int x = x3; x < x5; ++x) m.set_bit(h_bit(y4, x));
                            if (!m.empty()) {
                                table.emplace(m, PathWitness{0, x1, x1, x3, x5, y0, y2, y4});
                            }
                        }
                    }
                }
            }
        }
    }

    U.masks.reserve(table.size());
    U.witnesses.reserve(table.size());
    for (const auto& kv : table) {
        U.masks.push_back(kv.first);
        U.witnesses.push_back(kv.second);
    }

    U.edge_to_masks.assign(total_edges, {});
    for (int idx = 0; idx < static_cast<int>(U.masks.size()); ++idx) {
        const auto& m = U.masks[idx];
        for (int b = 0; b < total_edges; ++b) {
            if ((m.w[b >> 6] >> (b & 63)) & 1ULL) {
                U.edge_to_masks[b].push_back(idx);
            }
        }
    }
    return U;
}

struct BestResult {
    int best_edges = -1;
    std::vector<int> A;
    std::vector<int> B;
    std::mutex mtx;
};

void run_sa_probe(const Universe& U, int m, int n, double seconds, int threads, BestResult& best) {
    const int N = static_cast<int>(U.masks.size());
    const int target = m * n;
    std::atomic<bool> found{false};
    auto t0 = std::chrono::steady_clock::now();

    auto worker = [&](int tid) {
        std::mt19937_64 rng(0x123456789abcdef0ULL + static_cast<uint64_t>(tid) * 1337ULL);
        std::uniform_int_distribution<int> uni_mask(0, N - 1);
        std::uniform_real_distribution<double> uni01(0.0, 1.0);

        std::vector<int> A(m), B(n);

        auto init_disjoint = [&](std::vector<int>& vec) {
            Mask256 used{{0, 0, 0, 0}};
            for (size_t i = 0; i < vec.size(); ++i) {
                for (int tries = 0; tries < 500; ++tries) {
                    int cand = uni_mask(rng);
                    if (!intersects(used, U.masks[cand])) {
                        vec[i] = cand;
                        used = bit_or(used, U.masks[cand]);
                        break;
                    }
                    if (tries == 499) {
                        // restart
                        used = Mask256{{0, 0, 0, 0}};
                        i = static_cast<size_t>(-1);
                    }
                }
            }
        };

        auto score_pair = [&]() {
            int sc = 0;
            for (int i = 0; i < m; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (intersects(U.masks[A[i]], U.masks[B[j]])) ++sc;
                }
            }
            return sc;
        };

        init_disjoint(A);
        init_disjoint(B);
        int cur_score = score_pair();

        uint64_t iter = 0;
        double temp = 1.2;
        int stag = 0;

        while (!found.load(std::memory_order_relaxed)) {
            if ((iter & 4095ULL) == 0ULL) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                if (el >= seconds) break;
                temp = 1.2 * (1.0 - el / seconds) + 0.12;
            }
            ++iter;

            // Choose whether to mutate A or B
            bool mutA = ((iter & 1ULL) == 0ULL);
            if (mutA) {
                int slot = static_cast<int>(rng() % static_cast<uint64_t>(m));
                Mask256 otherA{{0, 0, 0, 0}};
                for (int i = 0; i < m; ++i) {
                    if (i != slot) otherA = bit_or(otherA, U.masks[A[i]]);
                }
                // Pick candidate: 75% guided by an uncovered B[j]'s unit edge, 25% uniform
                int cand = -1;
                int miss_j = -1;
                for (int j = 0; j < n; ++j) {
                    if (!intersects(U.masks[A[slot]], U.masks[B[j]])) {
                        miss_j = j;
                        break;
                    }
                }
                if (miss_j != -1 && (rng() & 3ULL) != 0ULL) {
                    // Pick a random set bit of B[miss_j]
                    const auto& bm = U.masks[B[miss_j]];
                    int bits[64];
                    int nb = 0;
                    for (int w = 0; w < 4; ++w) {
                        uint64_t x = bm.w[w];
                        while (x && nb < 64) {
                            int b = __builtin_ctzll(x);
                            bits[nb++] = (w << 6) + b;
                            x &= (x - 1);
                        }
                    }
                    if (nb > 0) {
                        int chosen_edge = bits[rng() % static_cast<uint64_t>(nb)];
                        const auto& bucket = U.edge_to_masks[chosen_edge];
                        for (int t = 0; t < 12; ++t) {
                            int c = bucket[rng() % bucket.size()];
                            if (!intersects(otherA, U.masks[c])) {
                                cand = c;
                                break;
                            }
                        }
                    }
                }
                if (cand == -1) {
                    for (int t = 0; t < 20; ++t) {
                        int c = uni_mask(rng);
                        if (!intersects(otherA, U.masks[c])) {
                            cand = c;
                            break;
                        }
                    }
                }
                if (cand == -1) continue;

                int old_deg = 0, new_deg = 0;
                for (int j = 0; j < n; ++j) {
                    if (intersects(U.masks[A[slot]], U.masks[B[j]])) ++old_deg;
                    if (intersects(U.masks[cand], U.masks[B[j]])) ++new_deg;
                }
                int delta = new_deg - old_deg;
                if (delta >= 0 || uni01(rng) < std::exp(delta / temp)) {
                    A[slot] = cand;
                    cur_score += delta;
                    if (delta > 0) stag = 0;
                }
            } else {
                int slot = static_cast<int>(rng() % static_cast<uint64_t>(n));
                Mask256 otherB{{0, 0, 0, 0}};
                for (int j = 0; j < n; ++j) {
                    if (j != slot) otherB = bit_or(otherB, U.masks[B[j]]);
                }
                int cand = -1;
                int miss_i = -1;
                for (int i = 0; i < m; ++i) {
                    if (!intersects(U.masks[A[i]], U.masks[B[slot]])) {
                        miss_i = i;
                        break;
                    }
                }
                if (miss_i != -1 && (rng() & 3ULL) != 0ULL) {
                    const auto& am = U.masks[A[miss_i]];
                    int bits[64];
                    int nb = 0;
                    for (int w = 0; w < 4; ++w) {
                        uint64_t x = am.w[w];
                        while (x && nb < 64) {
                            int b = __builtin_ctzll(x);
                            bits[nb++] = (w << 6) + b;
                            x &= (x - 1);
                        }
                    }
                    if (nb > 0) {
                        int chosen_edge = bits[rng() % static_cast<uint64_t>(nb)];
                        const auto& bucket = U.edge_to_masks[chosen_edge];
                        for (int t = 0; t < 12; ++t) {
                            int c = bucket[rng() % bucket.size()];
                            if (!intersects(otherB, U.masks[c])) {
                                cand = c;
                                break;
                            }
                        }
                    }
                }
                if (cand == -1) {
                    for (int t = 0; t < 20; ++t) {
                        int c = uni_mask(rng);
                        if (!intersects(otherB, U.masks[c])) {
                            cand = c;
                            break;
                        }
                    }
                }
                if (cand == -1) continue;

                int old_deg = 0, new_deg = 0;
                for (int i = 0; i < m; ++i) {
                    if (intersects(U.masks[A[i]], U.masks[B[slot]])) ++old_deg;
                    if (intersects(U.masks[A[i]], U.masks[cand])) ++new_deg;
                }
                int delta = new_deg - old_deg;
                if (delta >= 0 || uni01(rng) < std::exp(delta / temp)) {
                    B[slot] = cand;
                    cur_score += delta;
                    if (delta > 0) stag = 0;
                }
            }

            if (cur_score > best.best_edges) {
                std::lock_guard<std::mutex> lk(best.mtx);
                if (cur_score > best.best_edges) {
                    best.best_edges = cur_score;
                    best.A = A;
                    best.B = B;
                    if (cur_score == target) {
                        found.store(true, std::memory_order_relaxed);
                        break;
                    }
                }
            }

            if (++stag > 250000) {
                init_disjoint(A);
                init_disjoint(B);
                cur_score = score_pair();
                stag = 0;
            }
        }
    };

    std::vector<std::thread> pool;
    for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();
}

int main(int argc, char** argv) {
    for (int g : {6, 8, 10, 11}) {
        auto U = build_universe(g);
        std::printf("Grid {1..%d}^2: distinct B_3^m staircases = %zu (unit edges = %d)\n",
                    g, U.masks.size(), 2 * g * (g - 1));
    }
    std::fflush(stdout);

    auto U11 = build_universe(11);
    int threads = 16;
    if (argc >= 2) threads = std::max(1, std::atoi(argv[1]));

    struct Case { int m; int n; double sec; };
    std::vector<Case> cases = {
        {4, 6, 4.0},
        {5, 5, 4.0},
        {5, 6, 5.0},
        {6, 6, 15.0}
    };

    for (const auto& c : cases) {
        BestResult br;
        auto t0 = std::chrono::steady_clock::now();
        run_sa_probe(U11, c.m, c.n, c.sec, threads, br);
        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::printf("K_{%d,%d} on {1..11}^2: best_edges = %d / %d (%.3fs)\n",
                    c.m, c.n, br.best_edges, c.m * c.n, el);
        if (br.best_edges == c.m * c.n || (c.m == 6 && c.n == 6)) {
            std::printf("  Witness A (%d):\n", c.m);
            for (int i = 0; i < c.m; ++i) {
                const auto& w = U11.witnesses[br.A[i]];
                std::printf("    A[%d]: ori=%d x=(%d,%d,%d,%d) y=(%d,%d,%d)\n",
                            i, w.ori, w.x0, w.x1, w.x3, w.x5, w.y0, w.y2, w.y4);
            }
            std::printf("  Witness B (%d):\n", c.n);
            for (int j = 0; j < c.n; ++j) {
                const auto& w = U11.witnesses[br.B[j]];
                std::printf("    B[%d]: ori=%d x=(%d,%d,%d,%d) y=(%d,%d,%d)\n",
                            j, w.ori, w.x0, w.x1, w.x3, w.x5, w.y0, w.y2, w.y4);
            }
        }
        std::fflush(stdout);
    }
    return 0;
}
