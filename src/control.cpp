// independent spatial packing. each machine word is a complete row of one
// universe. compare full boards exactly. the demo instead packs candidate edits.
#include <algorithm>
#include <array>
#include <bitset>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <thread>
#include <vector>

using U = std::uint64_t;
using Board = std::array<U, 64>;
constexpr int SITES = 3072;

template <bool nonlinear, bool reverse = false> inline void layer(Board &grid, int phase) {
    const U left = 0x5555555555555555ULL << phase;
    for (int y = phase; y < 64; y += 2) {
        U &top = grid[y];
        U &bottom = grid[(y + 1) % 64];
        U a = top & left, b = ((top >> 1) | (top << 63)) & left;
        U c = bottom & left, d = ((bottom >> 1) | (bottom << 63)) & left;
        if constexpr (nonlinear && reverse)
            a ^= b & c;
        U parity = a ^ b ^ c ^ d;
        a ^= parity;
        b ^= parity;
        c ^= parity;
        d ^= parity;
        if constexpr (nonlinear && !reverse)
            a ^= b & c;
        top = a | (b << 1) | (b >> 63);
        bottom = c | (d << 1) | (d >> 63);
    }
}

template <bool nonlinear> int measure(unsigned seed, int span, const char *filename) {
    Board present{};
    unsigned state = seed;
    for (U &row : present)
        for (int x = 0; x < 64; x++) {
            state = 1664525u * state + 1013904223u;
            row |= U(state >> 31) << x;
        }
    std::vector<int> sites;
    for (int p = 0; p < 4096; p++)
        if (p % 64 < 16 || p % 64 >= 48 || p / 64 < 16 || p / 64 >= 48)
            sites.push_back(p);
    std::vector<Board> endpoints(SITES * span);
    std::vector<std::uint16_t> patterns(endpoints.size());
    auto run = [&](int i) {
        int age = 65 + i;
        Board past = present;
        for (int j = 1; j <= age; j++)
            layer<nonlinear, true>(past, j % 2);
        for (int j = 0; j < SITES; j++) {
            Board g = past;
            g[sites[j] / 64] ^= U(1) << (sites[j] % 64);
            for (int t = age; t > 0; t--)
                layer<nonlinear>(g, t % 2);
            int value = 0;
            for (int y = 30; y < 34; y++)
                for (int x = 30; x < 34; x++)
                    value = value * 2 + ((g[y] >> x) & 1);
            endpoints[i * SITES + j] = g;
            patterns[i * SITES + j] = static_cast<std::uint16_t>(value);
        }
    };
    // take a small balanced set of ages per worker.
    int workers = std::min<int>(span, std::clamp(std::thread::hardware_concurrency(), 1u, 16u));
    std::vector<std::thread> threads;
    for (int i = 0; i < workers; i++)
        threads.emplace_back([&, i] {
            for (int k = i; k < span; k += workers)
                run(k);
        });
    for (auto &t : threads)
        t.join();
    if (filename) {
        std::ofstream output(filename, std::ios::binary);
        output.write(reinterpret_cast<const char *>(patterns.data()),
                     patterns.size() * sizeof(patterns[0]));
        output.close();
        if (!output)
            throw std::runtime_error("could not write target records");
    }
    std::bitset<65536> distinct;
    for (auto p : patterns)
        distinct.set(p);
    std::sort(endpoints.begin(), endpoints.end());
    auto unique = std::unique(endpoints.begin(), endpoints.end()) - endpoints.begin();
    std::cout << (nonlinear ? "short" : "linear") << ',' << seed << ',' << span << ','
              << endpoints.size() << ',' << unique << ',' << distinct.count() << '\n';
    return 0;
}

bool decimal(std::string_view text, std::uint32_t &value) {
    const auto end = text.data() + text.size();
    const auto parsed = std::from_chars(text.data(), end, value);
    return parsed.ec == std::errc{} && parsed.ptr == end;
}

int main(int argc, char **argv) {
    try {
        if (argc == 4 || argc == 5) {
            std::string_view mode = argv[1];
            std::uint32_t seed, span;
            if (decimal(argv[2], seed) && decimal(argv[3], span) && span > 0 && span <= 65) {
                const char *file = argc == 5 ? argv[4] : nullptr;
                if (mode == "linear")
                    return measure<false>(seed, span, file);
                if (mode == "short")
                    return measure<true>(seed, span, file);
            }
        }
        std::cerr << "usage: control (short|linear) SEED SPAN[1..65] [binary readout file]\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
    }
    return 2;
}
