#include <array>
#include <cassert>
#include <cstdio>
#include <unordered_set>
#include <utility>
#include <vector>
using U = unsigned long long;
using Set = std::unordered_set<U>;
struct State {
    Set far, mixed, near, left, origin;
    std::array<Set, 4> tagged;
};
State expand(int k) {
    // solve D*a=P by direct coefficient recurrence for all 48 monomial basis
    // numerators simultaneously. no cartier machinery or prefix states.
    int m = 1 << k;
    std::array<std::vector<U>, 4> v;
    for (auto &p : v)
        p.resize(m * m);
    State states;
    for (int t = 0; t < m; t++) {
        auto &now = v[t % 4], &prev = v[(t + 3) % 4], &prev2 = v[(t + 2) % 4],
             &prev3 = v[(t + 1) % 4];
        for (int x = 0; x < m; x++)
            for (int y = 0; y < m; y++) {
                U ans = prev3[x * m + y];
                for (int dx = -1; dx <= 1; dx++)
                    for (int dy = -1; dy <= 1; dy++) {
                        if ((dx == 0) != (dy == 0))
                            continue;
                        int a = (x + m + dx) % m, b = (y + m + dy) % m;
                        ans ^= prev[a * m + b] ^ prev2[a * m + b];
                    }
                if (t < 3) {
                    int i = (x + 2) % m, j = (y + 2) % m;
                    if (i < 4 && j < 4)
                        ans ^= 1ULL << (i * 12 + j * 3 + t);
                }
                now[x * m + y] = ans;
                if ((x >= m / 4 && x < 3 * m / 4) || (y >= m / 4 && y < 3 * m / 4))
                    states.far.insert(ans);
                if ((x > 0 && x < m - 1) || (y > 0 && y < m - 1))
                    states.mixed.insert(ans);
                else
                    states.tagged[(x != 0) * 2 + (y != 0)].insert(ans);
                if (3 * m / 8 <= x && x < m / 2) {
                    states.near.insert(ans);
                    states.left.insert(ans & ((1ULL << 36) - 1));
                }
                if (x == 0 && y == 0)
                    states.origin.insert(ans);
            }
    }
    return states;
}
int main() {
    State prev;
    for (int k = 3; k <= 9; k++) {
        State s = expand(k);
        int tags = 0, miss = 0;
        for (const auto &x : s.tagged)
            tags += x.size();
        for (auto f : s.origin)
            miss += !s.left.count(f & ((1ULL << 36) - 1));
        printf("%d all far=%zu mixed=%zu tagged=%d origin=%zu interior=%zu misses=%d\n", k,
               s.far.size(), s.mixed.size(), tags, s.origin.size(), s.near.size(), miss);
        fflush(stdout);
        const unsigned origin[] = {8, 8, 8, 8, 8, 8, 8};
        const unsigned interior[] = {19, 61, 189, 543, 1171, 1405, 1417};
        const int expected[] = {8, 4, 0, 0, 0, 0, 0};
        assert(s.origin.size() == origin[k - 3] && s.near.size() == interior[k - 3]);
        assert(miss == expected[k - 3]);
        if (k >= 7)
            assert(s.far == s.mixed && s.far.size() == 1417);
        if (k >= 8)
            assert(prev.far == s.far && prev.mixed == s.mixed && prev.tagged == s.tagged);
        prev = std::move(s);
    }
}
