#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int rule[16];
static unsigned char g[128 * 128], h[128 * 128], initial[128 * 128];
static unsigned rand_state = 12345;
static unsigned highbit(void) {
    rand_state = rand_state * 1664525U + 1013904223U;
    return rand_state >> 31;
}
static void advance(int n, int phase, unsigned char *x) {
    for (int y = phase; y < n; y += 2)
        for (int a = phase; a < n; a += 2) {
            int b = (a + 1) % n, l = (y + 1) % n;
            int idx[4] = {n * y + a, n * y + b, n * l + a, n * l + b};
            int u = x[idx[0]] + 2 * x[idx[1]] + 4 * x[idx[2]] + 8 * x[idx[3]];
            for (int k = 0; k < 4; k++)
                x[idx[k]] = (rule[u] >> k) & 1;
        }
}
static void test(int n, int start, int bit, int linear, int one) {
    int d = 1;
    while (d * 2 <= n)
        d *= 2;
    for (int i = 0; i < n * n; i++)
        g[i] = h[i] = initial[i] = highbit();
    int r = ((bit / 2 + start) * n + (bit % 2 + start));
    h[r] ^= 1;
    for (int t = 1; t <= d; t++) {
        advance(n, (start + t - 1) % 2, g);
        advance(n, (start + t - 1) % 2, h);
        int diff = 0;
        for (int i = 0; i < n * n; i++)
            diff += g[i] != h[i];
        if (t < d && (t >= 2 || one))
            assert(diff >= 2);
        if (t == n && linear) {
            assert(diff == 1 && g[r] != h[r]);
            assert(!memcmp(g, initial, n * n));
        }
    }
}
static int ordering[24][4], nperms;
static void perm(int arr[4], int j, int used) {
    if (j == 4) {
        memcpy(ordering[nperms++], arr, 4 * sizeof(int));
        return;
    }
    for (int i = 0; i < 4; i++)
        if (!(used >> i & 1)) {
            arr[j] = i;
            perm(arr, j + 1, used | 1 << i);
        }
}
int main(void) {
    unsigned count = 0, no_one = 0;
    int p[4];
    perm(p, 0, 0);
    assert(nperms == 24);
    for (int k = 0; k < 24 * 24 * 24 * 24; k++) {
        int mask = 0;
        for (int w = 0; w < 16; w++) {
            int a = w & 1, b = (w >> 1) & 1, c = (w >> 2) & 1, d = w >> 3;
            int lower = (a ^ b ^ d) + 2 * (a ^ b ^ c);
            int idx = k;
            for (int j = 0; j < lower; j++)
                idx /= 24;
            rule[w] = 4 * lower + ordering[idx % 24][w & 3];
            mask |= 1 << rule[w];
        }
        assert(mask == 65535);
        int strong = 1;
        for (int w = 0; w < 16; w++)
            for (int j = 0; j < 4; j++)
                strong &= __builtin_popcount(rule[w] ^ rule[w ^ (1 << j)]) != 1;
        count++;
        no_one += strong;
        test(k % 2 ? 8 : 6, k % 2, (k >> 1) % 4, 0, strong);
    }
    printf("tested=%u strong=%u\n", count, no_one);
    assert(count == 331776 && no_one == 7704);
    const int linear[16] = {0, 14, 13, 3, 11, 5, 6, 8, 7, 9, 10, 4, 12, 2, 1, 15};
    const int short_rule[16] = {0, 15, 13, 3, 11, 5, 7, 8, 6, 9, 10, 4, 12, 2, 1, 14};
    for (int mode = 0; mode < 2; mode++) {
        memcpy(rule, mode ? short_rule : linear, sizeof rule);
        for (int n = 4; n <= 128; n += 2)
            for (int phase = 0; phase < 2; phase++)
                for (int bit = 0; bit < 4; bit++)
                    test(n, phase, bit, mode == 0, 1);
    }
    puts("tested linear and short all even sides from 4 to 128, phases 0 and 1, 4 starting "
         "corners, 1 random board per setting");
}
