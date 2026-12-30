// exhaustive inverse lookup for the short rule on apple silicon.
// coordinates increase to the right and down. the low bit of a 2x2 word is nw.
#include <dispatch/dispatch.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N = 64, SITES = 3072, AGES = 352, FIRST = 33, LANES = 128, TARGETS = 65536 };
typedef unsigned __int128 Cell;
extern void evolve(Cell *grid, unsigned age);

static uint8_t present[N * N], inverse[16];
static unsigned sites[SITES];
static uint16_t outcomes[AGES][SITES];
static uint32_t witness[TARGETS], hits[TARGETS];

static void initialise(uint32_t seed) {
    unsigned next = 0;
    for (int i = 0; i < N * N; i++) {
        seed = 1664525u * seed + 1013904223u;
        present[i] = seed >> 31;
        int x = i % N, y = i / N;
        if (x < 16 || x >= 48 || y < 16 || y >= 48)
            sites[next++] = i;
    }
    for (int i = 0; i < 16; i++) {
        int v = i ^ ((__builtin_parity(i)) ? 15 : 0);
        if ((v & 6) == 6)
            v ^= 1;
        inverse[v] = i;
    }
}

static void rewind_layer(uint8_t *g, int phase) {
    for (int y = phase; y < N; y += 2)
        for (int x = phase; x < N; x += 2) {
            int a = y * N + x, b = y * N + (x + 1) % N, c = (a + N) % (N * N),
                d = (b + N) % (N * N);
            int v = inverse[g[a] + 2 * g[b] + 4 * g[c] + 8 * g[d]];
            g[a] = v & 1;
            g[b] = (v >> 1) & 1;
            g[c] = (v >> 2) & 1;
            g[d] = v >> 3;
        }
}

static void search(void *unused, size_t index) {
    (void)unused;
    unsigned age = FIRST + index;
    uint8_t past[N * N];
    memcpy(past, present, sizeof past);
    for (unsigned t = 1; t <= age; t++)
        rewind_layer(past, t & 1);
    Cell grid[N * N];
    _Static_assert(SITES % LANES == 0, "partial batch");
    for (int base = 0; base < SITES; base += LANES) {
        for (int i = 0; i < N * N; i++)
            grid[i] = -(Cell)past[i];
        for (int r = 0; r < LANES; r++)
            grid[sites[base + r]] ^= (Cell)1 << r;
        evolve(grid, age);
        for (int r = 0; r < LANES; r++) {
            unsigned value = 0;
            for (int y = 30; y < 34; y++)
                for (int x = 30; x < 34; x++)
                    value = (value << 1) | ((grid[N * y + x] >> r) & 1);
            outcomes[index][base + r] = value;
        }
    }
}

static uint64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000u + t.tv_nsec;
}

int main(int argc, char **argv) {
    if ((argc != 2 && argc != 3) || (argc == 3 && strcmp(argv[2], "--raw") != 0)) {
        fprintf(stderr, "usage: solve SEED [--raw]\n");
        return 2;
    }
    // strtoul skips leading whitespace and can wrap a negative input to a valid seed.
    if (argv[1][0] < '0' || argv[1][0] > '9')
        return 2;
    char *end;
    unsigned long seed = strtoul(argv[1], &end, 10);
    if (*end || seed > UINT32_MAX)
        return 2;
    initialise((uint32_t)seed);
    uint64_t start = now_ns();
    dispatch_apply_f(AGES, DISPATCH_APPLY_AUTO, NULL, search);
    uint64_t duration = now_ns() - start;
    if (argc == 3)
        return fwrite(outcomes, sizeof outcomes, 1, stdout) != 1;
    memset(witness, 0xff, sizeof witness);
    for (unsigned age = 0; age < AGES; age++)
        for (unsigned p = 0; p < SITES; p++) {
            unsigned key = outcomes[age][p];
            if (hits[key]++ == 0)
                witness[key] = age * SITES + p;
        }
    // little-endian header in nanoseconds, then two dense arrays of uint32.
    return fwrite(&duration, sizeof duration, 1, stdout) != 1 ||
           fwrite(witness, sizeof witness, 1, stdout) != 1 ||
           fwrite(hits, sizeof hits, 1, stdout) != 1;
}
