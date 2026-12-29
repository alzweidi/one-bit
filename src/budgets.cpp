// exact iterative xor sumsets. at most 2^24 coefficients, all int64_t.
// input is a list of generators in binary basis coordinates, written in decimal.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Vector = std::vector<std::int64_t>;

void hadamard(Vector &v) {
    for (size_t half = 1; half < v.size(); half *= 2)
        for (size_t i = 0; i < v.size(); i += 2 * half)
            for (size_t j = i; j < i + half; ++j) {
                auto a = v[j], b = v[j + half];
                v[j] = a + b;
                v[j + half] = a - b;
            }
}

bool number(const std::string &s, unsigned &out) {
    const auto end = s.data() + s.size();
    auto r = std::from_chars(s.data(), end, out);
    return r.ec == std::errc{} && r.ptr == end;
}

int main(int argc, char **argv) {
    unsigned rank;
    if (argc != 2 || !number(argv[1], rank) || !rank || rank > 24)
        return 2;
    const unsigned n = 1u << rank;
    Vector generators(n);
    generators[0] = 1; // using fewer edits is permitted.
    unsigned count = 1;
    for (std::string token; std::cin >> token;) {
        unsigned i;
        if (!number(token, i) || i >= n)
            return 2;
        if (generators[i] == 0) {
            generators[i] = 1;
            ++count;
        }
    }
    std::cout << 1;
    if (count != 1)
        std::cout << ' ' << count;
    Vector reached = generators;
    hadamard(generators);
    while (count > 1 && count < n) {
        hadamard(reached);
        for (size_t i = 0; i < n; ++i)
            reached[i] *= generators[i];
        // for two indicator vectors the sum of absolute spectral products
        // is at most n^2 by cauchy-schwarz and parseval, including partial sums.
        hadamard(reached);
        unsigned next = 0;
        for (auto &v : reached) {
            if (v < 0 || v % n != 0 || v > std::int64_t(n) * n)
                return 3;
            v = v != 0;
            next += v;
        }
        if (next == count)
            break;
        count = next;
        std::cout << ' ' << count;
    }
    std::cout << '\n';
}
