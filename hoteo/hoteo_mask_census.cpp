// Fast C++20 112-bit mask census & exact symmetry/skeleton analyzer for neos-3603137-hoteo (K_{4,5} B_2-EPG on 8x8 grid)
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>

using u128 = unsigned __int128;

struct PathWitness {
    int ori; // 1 = HVH (y4=y2), 0 = VHV (x0=x1)
    int x0, x1, x3;
    int y0, y2, y4;
};

// Bit index in [0..111]:
// Horizontal unit edges: row y in [1..8], col-edge k in [1..7] ([k, k+1]) -> (y-1)*7 + (k-1) in [0..55]
// Vertical unit edges:   col x in [1..8], row-edge k in [1..7] ([k, k+1]) -> 56 + (x-1)*7 + (k-1) in [56..111]
inline u128 compute_mask(int ori, int x0, int x1, int x3, int y0, int y2, int y4) {
    u128 m = 0;
    auto add_h = [&](int y, int a, int b) {
        if (a > b) std::swap(a, b);
        for (int k = a; k < b; ++k) {
            m |= (u128(1) << ((y - 1) * 7 + (k - 1)));
        }
    };
    auto add_v = [&](int x, int a, int b) {
        if (a > b) std::swap(a, b);
        for (int k = a; k < b; ++k) {
            m |= (u128(1) << (56 + (x - 1) * 7 + (k - 1)));
        }
    };
    add_h(y0, x0, x1);
    add_h(y2, x1, x3);
    add_v(x1, y0, y2);
    add_v(x3, y2, y4);
    return m;
}

inline int popcnt128(u128 m) {
    return __builtin_popcountll(uint64_t(m)) + __builtin_popcountll(uint64_t(m >> 64));
}

int main() {
    std::map<u128, PathWitness> uniq;
    // ori = 1 (HVH, y4 = y2)
    for (int y0 = 1; y0 <= 8; ++y0)
    for (int y2 = 1; y2 <= 8; ++y2)
    for (int x0 = 1; x0 <= 8; ++x0)
    for (int x1 = 1; x1 <= 8; ++x1)
    for (int x3 = 1; x3 <= 8; ++x3) {
        u128 m = compute_mask(1, x0, x1, x3, y0, y2, y2);
        if (m != 0 && uniq.find(m) == uniq.end()) {
            uniq[m] = {1, x0, x1, x3, y0, y2, y2};
        }
    }
    // ori = 0 (VHV, x0 = x1)
    for (int x1 = 1; x1 <= 8; ++x1)
    for (int x3 = 1; x3 <= 8; ++x3)
    for (int y0 = 1; y0 <= 8; ++y0)
    for (int y2 = 1; y2 <= 8; ++y2)
    for (int y4 = 1; y4 <= 8; ++y4) {
        u128 m = compute_mask(0, x1, x1, x3, y0, y2, y4);
        if (m != 0 && uniq.find(m) == uniq.end()) {
            uniq[m] = {0, x1, x1, x3, y0, y2, y4};
        }
    }

    int ge4 = 0, ge5 = 0;
    std::map<int, int> by_lines;
    for (auto const& [m, w] : uniq) {
        int pc = popcnt128(m);
        if (pc >= 4) ++ge4;
        if (pc >= 5) ++ge5;
        int lines = 0;
        for (int r = 0; r < 8; ++r) if ((m >> (r * 7)) & 0x7FULL) ++lines;
        for (int c = 0; c < 8; ++c) if ((m >> (56 + c * 7)) & 0x7FULL) ++lines;
        by_lines[lines]++;
    }
    std::cout << "Total distinct nonzero 112-bit path masks: " << uniq.size() << "\n";
    std::cout << "Masks with popcount >= 4 (eligible for B): " << ge4 << "\n";
    std::cout << "Masks with popcount >= 5 (eligible for A): " << ge5 << "\n";
    for (auto [l, cnt] : by_lines) {
        std::cout << "  lines_used=" << l << " -> " << cnt << "\n";
    }
    return 0;
}
