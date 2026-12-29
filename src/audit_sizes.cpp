// exhaustive transposed search for the centred 4 by 5 readout.
// keep every possible mask in a byte table, indexed by its twenty bits.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <vector>

using Plane = std::vector<std::uint32_t>;

static void step(Plane &grid, int n, int phase) {
    for (int y = phase; y < n; y += 2) {
        auto *top = grid.data() + y*n;
        auto *bottom = grid.data() + ((y+1) % n)*n;
        for (int x = phase; x < n; x += 2) {
            const int right = x+1 == n ? 0 : x+1;
            const auto parity = top[x] ^ top[right] ^ bottom[x] ^ bottom[right];
            top[x] ^= parity;
            top[right] ^= parity;
            bottom[x] ^= parity;
            bottom[right] ^= parity;
        }
    }
}

struct Event {
    int age, x, y;
};

static void check(int n, int period, int expected_far, int expected_all, Event expected = {}) {
    Plane initial(n*n);
    for (int bit = 0; bit < 20; ++bit)
        initial[(n/2-2+bit/4)*n + n/2-2+bit%4] = 1u << (19-bit);
    Plane grid = initial;
    std::vector<unsigned char> seen(1u << 20);
    std::vector<Event> first(1u << 20);
    std::vector<unsigned> order;
    std::vector<int> region(n*n);
    for (int i = 0; i < n*n; ++i) {
        const int x = i%n - n/2, y = i/n - n/2;
        if (x < -n/4 || y < -n/4 || x >= n/4 || y >= n/4)
            region[i] = 2;
        else if (x < -2 || y < -2 || x >= 2 || y >= 3)
            region[i] = 1;
    }
    for (int t = 1; t <= period; ++t) {
        step(grid, n, t%2);
        for (int i = 0; i < n*n; ++i) {
            const auto m = grid[i];
            if (!region[i] || seen[m] >= region[i]) continue;
            if (!seen[m]) {
                first[m] = {t, i%n - n/2, i/n - n/2};
                order.push_back(m);
            }
            seen[m] = region[i];
        }
        // the next phase and all twenty test fields must return together.
        if (t%2 == 0 && (grid == initial) != (t == period))
            throw std::runtime_error("unexpected period of the readout fields");
    }
    const int far = std::count(seen.begin(), seen.end(), 2);
    const int all = static_cast<int>(order.size());
    std::printf("side %d, period %d, distant %d, exterior %d\n", n, period, far, all);
    if (far != expected_far || all != expected_all)
        throw std::runtime_error("unexpected catalogue size");
    for (auto mask : order) {
        if (seen[mask] != 1) continue;
        const auto event = first[mask];
        std::printf("first exterior-only change %05X at (%d, %d), age %d\n",
                    mask, event.x, event.y, event.age);
        if (mask != 0xb5a59 || event.age != expected.age ||
            event.x != expected.x || event.y != expected.y)
            throw std::runtime_error("first exterior-only event changed");
        // replay the site in forward order with a single scalar bit per cell.
        std::fill(grid.begin(), grid.end(), 0);
        grid[(event.y+n/2)*n + event.x+n/2] = 1;
        for (int t = event.age; t > 0; --t) step(grid, n, t%2);
        unsigned replay = 0;
        for (int i = 0; i < n*n; ++i)
            if (grid[i]) replay |= initial[i];
        if (replay != mask) throw std::runtime_error("forward replay failed");
        break;
    }
}

int main() {
    check(128, 128, 1994, 1994);
    check(192, 384, 1994, 2040, {157, -34, 33});
    check(384, 768, 1994, 2040, {317, -66, 65});
    check(512, 512, 1994, 1994);
    check(768, 1536, 1994, 2040, {637, -130, 129});
}
