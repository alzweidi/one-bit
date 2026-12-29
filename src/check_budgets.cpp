// direct set addition in the actual pixel coordinates of the readout.
// use a fixed collection of unconstrained pixels to index the allowed masks.
// this code is independent of the hadamard implementation and its basis choice.
#include <iostream>
#include <vector>
#include <cstdint>

using U = std::uint64_t;

int main() {
    int bits, rank;
    U free_pixels;
    if (!(std::cin >> bits >> rank >> free_pixels) || bits <= 0 || bits > 36 ||
        rank < 1 || rank > 24 || __builtin_popcountll(free_pixels) != rank ||
        (free_pixels >> bits))
        return 2;
    unsigned limit = 1u << rank;
    std::vector<unsigned> effects;
    std::vector<unsigned char> pairs(limit);
    U word;
    bool has_zero = false;
    while (std::cin >> word) {
        if (word >> bits)
            return 2;
        unsigned key = 0;
        for (int j = 0; j < bits; ++j)
            if ((free_pixels >> j) & 1)
                key = 2 * key + ((word >> j) & 1);
        if (pairs[key]) // require an injective projection and unique inputs.
            return 3;
        if (!word)
            has_zero = true;
        pairs[key] = 1;
        effects.push_back(key);
    }
    if (!std::cin.eof() || !has_zero)
        return 2;
    for (size_t i = 0; i < effects.size(); ++i)
        for (size_t j = 0; j <= i; ++j)
            pairs[effects[i] ^ effects[j]] = 1;
    unsigned total = 0;
    for (unsigned x = 0; x < limit; ++x) {
        if (pairs[x]) {
            ++total;
            continue;
        }
        bool found = false;
        for (unsigned y : effects)
            if (pairs[x ^ y]) {
                found = true;
                break;
            }
        if (!found)
            return 4;
    }
    std::cout << total << ' ' << limit << '\n';
}
