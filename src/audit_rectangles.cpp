#include <algorithm>
#include <cassert>
#include <cstdio>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U = unsigned long long;
using Set = std::unordered_set<U>;
Set check(int n, int w) {
    // direct finite torus transpose for whole window; strip arbitrary submask.
    // use all exterior and distance sources at each age, with exceptions for
    // sources in the window carried by one bit per candidate.
    std::vector<U> board(n * n);
    int o = n / 2 - w / 2;
    for (int i = 0; i < w; i++)
        for (int j = 0; j < w; j++)
            board[(o + i) * n + o + j] = 1ULL << (i * w + j);
    auto orig = board;
    Set far, out;
    std::unordered_map<U, U> locals;
    for (int age = 1; age <= n; age++) {
        int phase = age % 2;
        for (int y = phase; y < n; y += 2)
            for (int x = phase; x < n; x += 2) {
                auto &a = board[y * n + x], &b = board[y * n + (x + 1) % n],
                     &c = board[((y + 1) % n) * n + x], &d = board[((y + 1) % n) * n + (x + 1) % n];
                U t = a ^ b ^ c ^ d;
                a ^= t;
                b ^= t;
                c ^= t;
                d ^= t;
            }
        for (int y = 0; y < n; y++)
            for (int x = 0; x < n; x++) {
                U a = board[y * n + x];
                if (x >= o && x < o + w && y >= o && y < o + w)
                    locals[a] |= 1ULL << ((y - o) * w + x - o);
                else if (x < n / 4 || x >= 3 * n / 4 || y < n / 4 || y >= 3 * n / 4)
                    far.insert(a);
                else
                    out.insert(a);
            }
    }
    assert(board == orig);
    for (U u : out)
        assert(far.count(u));
    int cases = 0;
    for (int y0 = 0; y0 < w; y0++)
        for (int y1 = y0; y1 < w; y1++)
            for (int x0 = 0; x0 < w; x0++)
                for (int x1 = x0; x1 < w; x1++) {
                    U mask = 0;
                    for (int i = y0; i <= y1; i++)
                        for (int j = x0; j <= x1; j++)
                            mask |= 1ULL << (i * w + j);
                    Set subset;
                    for (U value : far)
                        subset.insert(value & mask);
                    for (auto [value, locations] : locals)
                        if (locations & ~mask)
                            assert(subset.count(value & mask));
                    ++cases;
                }
    printf("n=%d w=%d: far=%zu, local=%zu, rectangles checked=%d\n", n, w, far.size(),
           locals.size(), cases);
    fflush(stdout);
    return far;
}
int main() {
    for (int w : {4, 8}) {
        auto first = check(64 * w, w);
        auto next = check(128 * w, w);
        assert(first == next);
        assert(first.size() == (w == 4 ? 1147 : 17237));
    }
}
