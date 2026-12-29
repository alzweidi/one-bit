// exhaustive remote nonlinear edits. a raw record is the whole central 8x8
// patch in row order with its top-left cell in bit 63, little-endian on arm64.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <dispatch/dispatch.h>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using U = std::uint64_t;
using Cell = __uint128_t;
extern "C" void evolve(Cell *grid, unsigned age);
constexpr unsigned SIDE = 64, SITES = 3072, LANES = 128, FIRST = 33;
static_assert(SITES % LANES == 0);

struct Run {
    std::array<unsigned char, SIDE * SIDE> now{};
    std::array<unsigned, SITES> sites{};
    std::vector<U> outcomes;

    Run(std::uint32_t seed, unsigned span) : outcomes(span * SITES) {
        unsigned next = 0;
        for (unsigned i = 0; i < now.size(); ++i) {
            seed = 1664525U * seed + 1013904223U;
            now[i] = seed >> 31;
            unsigned x = i % SIDE, y = i / SIDE;
            if (x < 16 || x >= 48 || y < 16 || y >= 48)
                sites[next++] = i;
        }
    }

    static void search(void *context, size_t index) {
        auto &run = *static_cast<Run *>(context);
        auto past = run.now;
        unsigned age = FIRST + index;
        // inverse of the short rule 0fd3b57869a4c21e, nw at bit 0.
        constexpr int inverse[] = {0, 14, 13, 3, 11, 5, 8, 6, 7, 9, 10, 4, 12, 2, 15, 1};
        for (unsigned t = 1; t <= age; ++t) {
            for (unsigned y = t % 2; y < SIDE; y += 2) {
                for (unsigned x = t % 2; x < SIDE; x += 2) {
                    unsigned a = y * SIDE + x, b = y * SIDE + (x + 1) % SIDE;
                    unsigned c = (a + SIDE) % past.size(), d = (b + SIDE) % past.size();
                    int word = inverse[past[a] + 2 * past[b] + 4 * past[c] + 8 * past[d]];
                    past[a] = word & 1;
                    past[b] = word >> 1 & 1;
                    past[c] = word >> 2 & 1;
                    past[d] = word >> 3;
                }
            }
        }
        Cell grid[SIDE * SIDE];
        for (unsigned start = 0; start < SITES; start += LANES) {
            for (unsigned i = 0; i < past.size(); ++i)
                grid[i] = -Cell(past[i]);
            for (unsigned lane = 0; lane < LANES; ++lane)
                grid[run.sites[start + lane]] ^= Cell(1) << lane;
            evolve(grid, age);
            for (unsigned lane = 0; lane < LANES; ++lane) {
                U bits = 0;
                for (unsigned y = 28; y < 36; ++y)
                    for (unsigned x = 28; x < 36; ++x)
                        bits = (bits << 1) | U((grid[y * SIDE + x] >> lane) & 1);
                run.outcomes[index * SITES + start + lane] = bits;
            }
        }
    }
};

// an odd dimension includes the extra cell on the right or bottom.
U crop(U bits, unsigned width, unsigned height) {
    const unsigned x = 4 - width / 2, y = 4 - height / 2;
    const U mask = (U(1) << width) - 1;
    U result = 0;
    for (unsigned r = y; r < y + height; ++r)
        result = (result << width) | ((bits >> (64 - 8 * r - x - width)) & mask);
    return result;
}

template <unsigned W, unsigned H>
unsigned dense(const std::vector<U> &values, unsigned *complete = nullptr) {
    constexpr unsigned capacity = 1U << (W * H);
    std::vector<U> seen(capacity / 64);
    unsigned unique = 0;
    for (unsigned i = 0; i < values.size(); ++i) {
        unsigned key = crop(values[i], W, H);
        U &word = seen[key / 64];
        const U bit = U(1) << (key % 64);
        if (word & bit)
            continue;
        word |= bit;
        if (++unique == capacity) {
            if (complete)
                *complete = FIRST + i / SITES;
            break;
        }
    }
    return unique;
}

void report(Run &run, unsigned seed, unsigned span) {
    auto &v = run.outcomes;
    unsigned full = 0;
    unsigned a = dense<4, 4>(v), b = dense<4, 5>(v, &full), c = dense<5, 5>(v);
    // exact sorting keeps memory proportional to edit count even for 64-bit targets.
    // isolate the first 32 ages to test if larger images repeat only near the start.
    const auto split = v.begin() + SITES * std::min(32u, span);
    std::sort(v.begin(), split);
    const size_t early = split - std::unique(v.begin(), split);
    v.erase(split - early, split);
    std::sort(v.begin(), v.end());
    size_t e = std::unique(v.begin(), v.end()) - v.begin();
    v.resize(e);
    for (auto &bits : v)
        bits = crop(bits, 6, 6);
    std::sort(v.begin(), v.end());
    size_t d = std::unique(v.begin(), v.end()) - v.begin();
    std::cout << "seed,first_age,last_age,edits,distinct_4x4,distinct_4x5,distinct_5x5,"
                 "distinct_6x6,distinct_8x8,complete_4x5_age,duplicate_8x8_ages_33_64\n"
              << seed << ',' << FIRST << ',' << FIRST + span - 1 << ',' << span * SITES << ',' << a
              << ',' << b << ',' << c << ',' << d << ',' << e << ',';
    if (full)
        std::cout << full;
    std::cout << ',' << early << '\n';
}

U number(std::string_view arg, U min, U max, int base = 10) {
    U value = 0;
    auto end = arg.data() + arg.size();
    auto parsed = std::from_chars(arg.data(), end, value, base);
    if (parsed.ec != std::errc{} || parsed.ptr != end || value < min || value > max)
        throw std::invalid_argument("out of range");
    return value;
}

int main(int argc, char **argv) {
    try {
        bool raw = argc == 4 && std::string_view(argv[3]) == "--raw";
        bool full = argc == 4 && std::string_view(argv[3]) == "--full-index";
        if (argc != 3 && argc != 6 && !raw && !full)
            throw std::invalid_argument("invalid arguments");
        unsigned seed = number(argv[1], 0, UINT32_MAX), span = number(argv[2], 1, 8192);
        unsigned w = 0, h = 0;
        U target = 0;
        if (argc == 6) {
            w = number(argv[3], 1, 8);
            h = number(argv[4], 1, 8);
            target = number(argv[5], 0, UINT64_MAX >> (64 - w * h), 16);
        }
        Run run(seed, span);
        dispatch_apply_f(span, dispatch_get_global_queue(DISPATCH_QUEUE_PRIORITY_DEFAULT, 0), &run,
                         Run::search);
        auto &v = run.outcomes;
        if (raw)
            return std::fwrite(v.data(), sizeof(U), v.size(), stdout) != v.size();
        if (full) {
            // entries are edit indices, ordered by age then by legal cell in row-major order.
            std::vector<std::uint32_t> first(1U << 20, UINT32_MAX);
            for (std::uint32_t i = 0; i < v.size(); ++i) {
                auto &index = first[crop(v[i], 4, 5)];
                if (index == UINT32_MAX)
                    index = i;
            }
            return std::fwrite(first.data(), sizeof(first[0]), first.size(), stdout) !=
                   first.size();
        }
        if (argc == 3) {
            report(run, seed, span);
            return 0;
        }
        unsigned count = 0, first = 0;
        for (unsigned i = 0; i < v.size(); ++i)
            if (crop(v[i], w, h) == target && count++ == 0)
                first = i;
        std::cout << "seed,width,height,target,edits,hits,age,x,y\n"
                  << seed << ',' << w << ',' << h << ',' << std::hex << target << std::dec << ','
                  << v.size() << ',' << count << ',';
        if (count) {
            unsigned p = run.sites[first % SITES];
            std::cout << FIRST + first / SITES << ',' << p % SIDE << ',' << p / SIDE;
        } else {
            std::cout << ",,";
        }
        std::cout << '\n';
    } catch (const std::invalid_argument &) {
        std::cerr << "usage: large_targets SEED COUNT[1..8192] [--raw | --full-index | WIDTH[1..8] "
                     "HEIGHT[1..8] HEX]\n";
        return 2;
    }
}
