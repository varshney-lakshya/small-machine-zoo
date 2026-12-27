/* enum42.c -- mirror of URTMMeta/Enum42.lean: the codes kept by okP at each level (experiment, layer 3).
   A code is 8 fields < 25 (field i: state i/2, symbol i%2; 0 = no rule, else e-1 = next*6 + write*3 + dir).
   okP(prefix) = row signatures nondecreasing  and  every pair of nonzero fields with the same target has the
   same direction and different written symbols.
   usage: enum42 count            -> number of kept prefixes per level and per first row
          enum42 list K           -> the kept codes whose first row is K (= field0 * 25 + field1), one number per
                                     line: sum of field i << 5*(7-i)  (the census encoding) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int sigE(int e) { return e ? 1 + (e - 1) % 6 : 0; }
static int pairOK(int a, int b) {
    if (!a || !b) return 1;
    if ((a - 1) / 6 != (b - 1) / 6) return 1;
    return (a - 1) % 3 == (b - 1) % 3 && (a - 1) % 6 / 3 != (b - 1) % 6 / 3;
}
static int p[8];
static long long cnt[5], per1[625];
static int listk = -1;
static int okrow(int m) {            /* rows 0..m are filled */
    if (m > 0) {
        int s0 = sigE(p[2 * m - 2]) * 7 + sigE(p[2 * m - 1]), s1 = sigE(p[2 * m]) * 7 + sigE(p[2 * m + 1]);
        if (s0 > s1) return 0;
    }
    for (int j = 2 * m; j < 2 * m + 2; j++)
        for (int i = 0; i < j; i++) if (!pairOK(p[i], p[j])) return 0;
    return 1;
}
static void rec(int m) {
    if (m == 4) {
        cnt[4]++; per1[p[0] * 25 + p[1]]++;
        if (listk >= 0) {
            unsigned long long c = 0;
            for (int i = 0; i < 8; i++) c |= (unsigned long long)p[i] << (5 * (7 - i));
            printf("%llu\n", c);
        }
        return;
    }
    for (int k = 0; k < 625; k++) {
        if (m == 0 && listk >= 0 && listk < 625 && k != listk) continue;
        p[2 * m] = k / 25; p[2 * m + 1] = k % 25;
        if (!okrow(m)) continue;
        if (m < 3) cnt[m + 1]++;
        rec(m + 1);
    }
}
int main(int argc, char **argv) {
    if (argc >= 3 && !strcmp(argv[1], "list")) listk = atoi(argv[2]);
    if (argc >= 2 && !strcmp(argv[1], "all")) listk = 625;      /* every kept code */
    rec(0);
    if (listk < 0) {
        printf("level1 %lld level2 %lld level3 %lld leaves %lld\n", cnt[1], cnt[2], cnt[3], cnt[4]);
        int nz = 0; long long mx = 0; int amx = 0;
        for (int k = 0; k < 625; k++) if (per1[k]) { nz++; if (per1[k] > mx) { mx = per1[k]; amx = k; } }
        printf("first rows with leaves %d, largest %lld at %d\n", nz, mx, amx);
        for (int k = 0; k < 625; k++) if (per1[k]) printf("%d %lld\n", k, per1[k]);
    }
    return 0;
}
