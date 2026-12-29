// exact three-layer return counts for reversible block cellular automata.
// bits 0,1,2,3 refer to nw, ne, sw, se. a layer is one tiling, not a cycle.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using Rule = std::array<int, 16>;
using Order = std::array<int, 4>;
constexpr char digits[] = "0123456789abcdef";
int weight(unsigned v) { return __builtin_popcount(v); }

Rule parse(const std::string &s) {
    if (s.size() != 16)
        throw std::invalid_argument("need 16 hexadecimal digits");
    Rule rule{};
    int seen = 0;
    for (int i = 0; i < 16; i++) {
        size_t v = std::string(digits).find(s[i]);
        if (v >= 16 || (seen & (1 << v)))
            throw std::invalid_argument("need a permutation of 0123456789abcdef");
        seen |= 1 << v;
        rule[i] = static_cast<int>(v);
    }
    return rule;
}

template <size_t N> std::string label(const std::array<int, N> &values) {
    std::string s;
    for (int v : values)
        s.push_back(digits[v]);
    return s;
}

int rewire(int word, const Order &order) {
    int value = 0;
    for (int k = 0; k < 4; k++)
        value |= ((word >> order[k]) & 1) << k;
    return value;
}

struct Count {
    int damage[5] = {};
    // third tiling's nine possible receiving blocks, in row-major order.
    int landing[9] = {};
    static constexpr int denominator = 64 * 4096 * 16;
    int total() const {
        int n = 0;
        for (int v : landing)
            n += v;
        return n;
    }
};

// after the first update the central 2x2 square straddles four new tiles.
// each has three unconditioned bits. a split can only return in layer 3
// if all changed layer-2 outputs enter one tile of the third partition.
Count count(const Rule &rule) {
    Count result;
    int inputs[4][2][8];
    for (int k = 0; k < 4; k++)
        for (int b = 0; b < 2; b++)
            for (int t = 0; t < 8; t++) {
                const int low = (1 << k) - 1;
                inputs[k][b][t] = (t & low) | (b << k) | ((t & ~low) << 1);
            }

    for (int original = 0; original < 16; original++)
        for (int flip = 0; flip < 4; flip++) {
            const int first = rule[original], diff = first ^ rule[original ^ (1 << flip)];
            result.damage[weight(diff)]++;
            if (weight(diff) < 2)
                continue;
            for (int env = 0; env < 4096; env++) {
                int words[4], target = -1;
                bool fits = true;
                for (int tile = 0; tile < 4; tile++) {
                    int pos = 3 - tile;
                    int in = inputs[pos][(first >> tile) & 1][(env >> (3 * tile)) & 7];
                    words[tile] = rule[in];
                    if (!(diff & (1 << tile)))
                        continue;
                    int delta = words[tile] ^ rule[in ^ (1 << pos)];
                    // each distinct output goes to a different layer-3 tile.
                    if (weight(delta) != 1) {
                        fits = false;
                        break;
                    }
                    int out = __builtin_ctz(static_cast<unsigned>(delta));
                    int dest = (tile & 1) + (out & 1) + 3 * ((tile >> 1) + (out >> 1));
                    if (target >= 0 && target != dest) {
                        fits = false;
                        break;
                    }
                    target = dest;
                }
                if (!fits)
                    continue;
                int fixed = 0, baseline = 0, changed = 0;
                for (int tile = 0; tile < 4; tile++) {
                    int x = target % 3 - (tile & 1), y = target / 3 - (tile >> 1);
                    if (x < 0 || x > 1 || y < 0 || y > 1)
                        continue;
                    int from = x + 2 * y, to = 3 - from;
                    fixed |= 1 << to;
                    baseline |= ((words[tile] >> from) & 1) << to;
                    changed |= ((diff >> tile) & 1) << to;
                }
                // outside bits come from independent uniform tiles. summing
                // all 16 completions repeats each allowed completion equally.
                for (int extra = 0; extra < 16; extra++) {
                    int in = baseline | (extra & ~fixed);
                    if (weight(rule[in] ^ rule[in ^ changed]) == 1)
                        result.landing[target]++;
                }
            }
        }
    return result;
}

void header() {
    std::cout << "input,output,table,d1,d2,d3,d4,split3,denom,nw,n,ne,w,centre,e,sw,s,se\n";
}
void emit(const Rule &original, const Order &in, const Order &out) {
    Rule r{};
    for (int i = 0; i < 16; i++)
        r[i] = rewire(original[rewire(i, in)], out);
    auto result = count(r);
    std::cout << label(in) << ',' << label(out) << ',' << label(r);
    for (int j = 1; j <= 4; j++)
        std::cout << ',' << result.damage[j];
    std::cout << ',' << result.total() << ',' << Count::denominator;
    for (int n : result.landing)
        std::cout << ',' << n;
    std::cout << '\n';
}

// independent check: two complete toroidal boards, no conditioning, shortcuts,
// or pruning. each trial draws a new board and a random source corner.
using Board = std::vector<unsigned char>;
void advance(Board &g, int n, int phase, const Rule &r) {
    for (int y = phase; y < n; y += 2)
        for (int x = phase; x < n; x += 2) {
            int a = y * n + x, b = y * n + (x + 1) % n, c = ((y + 1) % n) * n + x,
                d = ((y + 1) % n) * n + (x + 1) % n;
            int v = r[g[a] + 2 * g[b] + 4 * g[c] + 8 * g[d]];
            g[a] = v & 1;
            g[b] = (v >> 1) & 1;
            g[c] = (v >> 2) & 1;
            g[d] = v >> 3;
        }
}
int distance(const Board &a, const Board &b) {
    int changes = 0;
    for (size_t k = 0; k < a.size(); k++)
        changes += a[k] != b[k];
    return changes;
}
void simulate(const Rule &r, int n, int trials, unsigned seed) {
    if (n < 6 || n > 512 || (n % 2))
        throw std::invalid_argument("side must be even from 6 through 512");
    std::mt19937_64 rng(seed);
    Board a(n * n), b(n * n);
    int immediate = 0, split2 = 0, split3 = 0;
    for (int trial = 0; trial < trials; trial++) {
        uint64_t stream = 0;
        for (int i = 0; i < n * n; i++) {
            if (i % 64 == 0)
                stream = rng();
            a[i] = stream & 1;
            stream >>= 1;
        }
        b = a;
        int k = rng() & 3;
        b[(2 + k / 2) * n + 2 + k % 2] ^= 1;
        for (int j = 0; j < 3; j++) {
            advance(a, n, j & 1, r);
            advance(b, n, j & 1, r);
            if (distance(a, b) == 1) {
                if (j == 0)
                    immediate++;
                if (j == 1)
                    split2++;
                if (j == 2)
                    split3++;
                break;
            }
        }
    }
    std::cout << "table,side,trials,seed,immediate,split2,split3\n"
              << label(r) << ',' << n << ',' << trials << ',' << seed << ',' << immediate << ','
              << split2 << ',' << split3 << '\n';
}
int number(const std::string &text) {
    size_t len = 0;
    int v = std::stoi(text, &len);
    if (len != text.size() || v <= 0)
        throw std::invalid_argument("expected a positive integer");
    return v;
}
int main(int argc, char **argv) {
    try {
        if (argc >= 3) {
            auto rule = parse(argv[2]);
            std::string command = argv[1];
            if (argc == 6 && command == "simulate") {
                simulate(rule, number(argv[3]), number(argv[4]), number(argv[5]));
                return 0;
            }
            if (argc == 3 && (command == "exact" || command == "survey")) {
                header();
                Order in{0, 1, 2, 3}, out = in;
                do {
                    do {
                        emit(rule, in, out);
                    } while (command == "survey" && std::next_permutation(out.begin(), out.end()));
                } while (command == "survey" && std::next_permutation(in.begin(), in.end()));
                return 0;
            }
        }
        std::cerr
            << "usage: returns (exact|survey) TABLE  or  returns simulate TABLE SIDE TRIALS SEED\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
    }
    return 2;
}
