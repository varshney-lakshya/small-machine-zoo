/* ner_dfa.c -- the same classification as ner_dfa.py, in C (experiment, layer 3; any DFA is sound for the checkers,
 * the signature only decides how precise it is).
 * usage: ner_dfa CODE M E [T [CAP [G]]]  -> left DFA and right DFA (dfa_ih format); exit 3 if a side needs more than
 * CAP states.
 * A half tape h (nearest cell first) is classified by: is it blank, and for every context (state, head symbol, other
 * half o of length <= M without trailing blanks) the outcome of the run: -1 if it does not halt within T steps or
 * leaves the starting hull by more than G cells on a side, otherwise min(growth of the hull, E). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int has, q, w, d; } Rule;
static Rule U0[4][2], U[4][2];
static int M, E, CAP, G; static long T;
static int nother; static int olen[1 << 12]; static unsigned ob[1 << 12];
static unsigned char *tape; static int org, tsize;
static int nctx, siglen;
static signed char *sigs; static int nreps; static unsigned char **reps; static int *replen;
static int *htab; static int hsize;
static int outcome(const unsigned char *h, int hl, int q, int s, int oi) {
  int ol = olen[oi]; int lo0 = -ol, hi0 = hl, lo = lo0, hi = hi0, pos = 0, res = -1;
  tape[org] = s; for (int i = 0; i < hl; i++) tape[org + 1 + i] = h[i];
  for (int i = 0; i < ol; i++) tape[org - 1 - i] = (ob[oi] >> i) & 1;
  for (long t = 0; t < T; t++) {
    Rule *r = &U[q][tape[org + pos]];
    if (!r->has) { res = (lo0 - lo) + (hi - hi0); if (res > E) res = E; break; }
    tape[org + pos] = r->w; pos += r->d; q = r->q;
    if (pos < lo) { lo = pos; if (lo0 - lo > G) break; } else if (pos > hi) { hi = pos; if (hi - hi0 > G) break; }
  }
  memset(tape + org + lo - 1, 0, hi - lo + 3);
  return res;
}
static void sig(const unsigned char *h, int hl, signed char *out) {
  while (hl > 0 && !h[hl - 1]) hl--;
  out[0] = hl == 0; int k = 1;
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) for (int o = 0; o < nother; o++) out[k++] = outcome(h, hl, q, s, o);
}
static unsigned hash(const signed char *x) { unsigned h = 2166136261u; for (int i = 0; i < siglen; i++) { h ^= (unsigned char)x[i]; h *= 16777619u; } return h; }
static int lookup(const signed char *x, int add) {
  unsigned i = hash(x) % hsize;
  while (htab[i] >= 0) { if (!memcmp(sigs + (long)htab[i] * siglen, x, siglen)) return htab[i]; i = (i + 1) % hsize; }
  if (!add) return -1;
  htab[i] = nreps; memcpy(sigs + (long)nreps * siglen, x, siglen); return nreps;
}
static int side(int sign, int **delta) {
  for (int q = 0; q < 4; q++) for (int s = 0; s < 2; s++) { U[q][s] = U0[q][s]; U[q][s].d *= sign; }
  nreps = 0; for (int i = 0; i < hsize; i++) htab[i] = -1;
  signed char *g = malloc(siglen); unsigned char *h = malloc(CAP + 8);
  sig(h, 0, g); lookup(g, 1); reps[0] = malloc(1); replen[0] = 0; nreps = 1;
  int *d = malloc(sizeof(int) * 2 * (CAP + 1));
  for (int i = 0; i < nreps; i++)
    for (int s = 0; s < 2; s++) {
      int hl = replen[i] + 1; h[0] = s; memcpy(h + 1, reps[i], replen[i]);
      while (hl > 0 && !h[hl - 1]) hl--;
      sig(h, hl, g);
      int id = lookup(g, 0);
      if (id < 0) { if (nreps >= CAP) return -1; id = lookup(g, 1); reps[id] = malloc(hl + 1); memcpy(reps[id], h, hl); replen[id] = hl; nreps++; }
      d[2 * i + s] = id;
    }
  *delta = d; return nreps;
}
int main(int argc, char **argv) {
  unsigned long long code = strtoull(argv[1], 0, 10); M = atoi(argv[2]); E = atoi(argv[3]);
  T = argc > 4 ? atol(argv[4]) : 2000; CAP = argc > 5 ? atoi(argv[5]) : 60; G = argc > 6 ? atoi(argv[6]) : 24;
  for (int i = 0; i < 8; i++) { int c = (code >> (5 * (7 - i))) & 31; U0[i >> 1][i & 1].has = c != 0;
    if (c) { c--; U0[i >> 1][i & 1].q = c / 6; U0[i >> 1][i & 1].w = (c % 6) / 3; U0[i >> 1][i & 1].d = c % 3 - 1; } }
  /* the other halves in the order of the Python version does not matter for the classes */
  nother = 0; olen[nother] = 0; ob[nother++] = 0;
  for (int m = 1; m <= M; m++) for (unsigned x = 0; x < (1u << m); x++) if ((x >> (m - 1)) & 1) { olen[nother] = m; ob[nother++] = x; }
  nctx = 8 * nother; siglen = nctx + 1;
  tsize = 2 * (CAP + G + M + 16); tape = calloc(tsize, 1); org = tsize / 2;
  sigs = malloc((long)(CAP + 2) * siglen); reps = malloc(sizeof(*reps) * (CAP + 2)); replen = malloc(sizeof(int) * (CAP + 2));
  hsize = 4 * CAP + 64; htab = malloc(sizeof(int) * hsize);
  for (int k = 0; k < 2; k++) {
    int *d; int n = side(k == 0 ? -1 : 1, &d);
    if (n < 0) return 3;
    printf("%d\n", n); for (int i = 0; i < n; i++) printf("%d %d\n", d[2 * i], d[2 * i + 1]);
  }
  return 0;
}
