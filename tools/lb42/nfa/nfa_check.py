"""nfa_check.py -- independent check of an annotated weighted certificate (see sat_n.py for the format).

  nfa_check.py CERT.json [K [STEPS]]

1. the conditions of the certificate, read off the definition (not the CNF);
2. a run test: for every state, head symbol and pair of half tapes of length <= K (default 4), annotate the
   start with the deterministic sub-automaton, follow the machine for STEPS steps (default 400) updating the
   annotation by the certificate's choices, and check at every step: the node is not dead, the annotation is a
   run of the automata, Phi does not increase while the node is live, imm is never left and never halts, and
   Phi >= number of cells up to the last non-blank cell on each side.
Prints "OK ..." or "FAIL reason".  Layer 3: this is a test of the certificate, not a proof.
"""
import sys
import json
import itertools


def decode(code):
    U = {}
    for i in range(8):
        c = (code >> (5 * (7 - i))) & 31
        if c:
            c -= 1
            U[(i >> 1, i & 1)] = ((c % 6) // 3, c % 3 - 1, c // 6)
    return U


def fail(msg):
    print('FAIL', msg)
    sys.exit(1)


C = json.load(open(sys.argv[1]))
K = int(sys.argv[2]) if len(sys.argv) > 2 else 4
STEPS = int(sys.argv[3]) if len(sys.argv) > 3 else 400
U = decode(C['code'])
N = {'L': C['nL'], 'R': C['nR']}
G = C['G']
T = {X: {(m, s, lam): wt for m, s, lam, wt in C['t' + X]} for X in 'LR'}
INI = {X: {(m, s): lam for m, s, lam in C['i' + X]} for X in 'LR'}
Z = {X: set(C['z' + X]) for X in 'LR'}
ST = {(q, s, a, b): (st, g) for q, s, a, b, st, g in C['nodes']}
CH = {}
for q, s, a, b, m, s1, l2 in C['choice']:
    CH.setdefault((q, s, a, b, m, s1), []).append(l2)

# ---- 1. conditions ----
for X in 'LR':
    n = N[X]
    if 0 not in Z[X] or T[X].get((0, 0, 0)) != 0:
        fail('blank loop ' + X)
    for (m, s, lam), wt in T[X].items():
        if not (0 <= m < n and 0 <= lam < n and s in (0, 1)):
            fail('range ' + X)
        zero = (s == 0 and m in Z[X] and lam in Z[X])
        if zero != (wt == 0) or wt < 0:
            fail('weight zero iff blank transition %s %s' % (X, (m, s, lam, wt)))
        if lam in Z[X] and not (m in Z[X] and s == 0):
            fail('transition into Z from outside %s %s' % (X, (m, s, lam)))
    for lam in Z[X]:
        if not any((m, 0, lam) in T[X] for m in Z[X]):
            fail('Z state without blank predecessor ' + X)
    for m in range(n):
        for s in (0, 1):
            if (m, s) not in INI[X] or (m, s, INI[X][(m, s)]) not in T[X]:
                fail('init not a transition ' + X)
    if INI[X][(0, 0)] != 0:
        fail('init blank ' + X)
reach = {}
for X in 'LR':
    r = {0}
    while True:
        r2 = r | {INI[X][(m, s)] for m in r for s in (0, 1)}
        if r2 == r:
            break
        r = r2
    reach[X] = r
for v, (st, g) in ST.items():
    q, s, a, b = v
    if st not in ('dead', 'imm', 'live') or not 0 <= g <= G:
        fail('node value')
    if a in reach['L'] and b in reach['R'] and st == 'dead':
        fail('start node dead %s' % (v,))
    if st == 'dead':
        continue
    if (q, s) not in U:
        if st == 'imm':
            fail('imm node without a rule %s' % (v,))
        continue
    t, d, q2 = U[(q, s)]

    def edge(u, gain, loss):
        su, gu = ST[u]
        if su == 'dead':
            return False
        if st == 'imm' and su != 'imm':
            return False
        return su == 'imm' or gu + gain <= g + loss

    if d == 0:
        if not edge((q2, t, a, b), 0, 0):
            fail('stay edge %s' % (v,))
        continue
    A, B = ('L', 'R') if d > 0 else ('R', 'L')
    la, lb = (a, b) if d > 0 else (b, a)
    for (m, s1, lam), wpop in T[B].items():
        if lam != lb:
            continue
        ok = False
        for l2 in CH.get((q, s, a, b, m, s1), []):
            if (la, t, l2) not in T[A]:
                continue
            u = (q2, s1, l2, m) if d > 0 else (q2, s1, m, l2)
            if edge(u, T[A][(la, t, l2)], wpop):
                ok = True
                break
        if not ok:
            fail('no valid push for %s pop %s' % (v, (m, s1)))

# ---- 2. run test ----
def annotate(X, cells):            # cells: far -> near; returns list of (symbol, mu, lam)
    out = []
    m = 0
    for s in cells:
        lam = INI[X][(m, s)]
        out.append((s, m, lam))
        m = lam
    return out


def state(ann):
    return ann[-1][2] if ann else 0


def phi(X, ann):
    return sum(T[X][(m, s, lam)] for s, m, lam in ann)


def span(ann):
    for i, (s, m, lam) in enumerate(ann):
        if s != 0:
            return len(ann) - i
    return 0


runs = 0
for q0 in range(4):
    for s0 in (0, 1):
        for kl in range(K + 1):
            for kr in range(K + 1):
                for lt in itertools.product((0, 1), repeat=kl):
                    for rt in itertools.product((0, 1), repeat=kr):
                        ann = {'L': annotate('L', lt), 'R': annotate('R', rt)}
                        zs = {'L': 0, 'R': 0}        # state of an empty list (moves inside Z)
                        q, s = q0, s0
                        best = None
                        for step in range(STEPS):
                            lam = {X: (state(ann[X]) if ann[X] else zs[X]) for X in 'LR'}
                            v = (q, s, lam['L'], lam['R'])
                            st, g = ST[v]
                            if st == 'dead':
                                fail('run reaches a dead node %s from %s' % (v, (q0, s0, lt, rt)))
                            p = phi('L', ann['L']) + phi('R', ann['R']) + g
                            if span(ann['L']) + span(ann['R']) > p and st == 'live':
                                fail('Phi below the span at %s from %s' % (v, (q0, s0, lt, rt)))
                            if best == 'imm':
                                if st != 'imm':
                                    fail('imm left at %s' % (v,))
                            elif st == 'imm':
                                best = 'imm'
                            else:
                                if best is not None and p > best:
                                    fail('Phi increases at %s from %s step %d' % (v, (q0, s0, lt, rt), step))
                                best = p
                            if (q, s) not in U:
                                if st == 'imm':
                                    fail('imm halts')
                                break
                            t, d, q2 = U[(q, s)]
                            if d == 0:
                                q, s = q2, t
                                continue
                            A, B = ('L', 'R') if d > 0 else ('R', 'L')
                            if ann[B]:
                                s1, m, lam1 = ann[B].pop()
                                if lam1 != lam[B]:
                                    fail('annotation broken')
                                if not ann[B]:
                                    zs[B] = m
                            else:
                                s1 = 0
                                m = next(m for m in sorted(Z[B]) if (m, 0, lam[B]) in T[B])
                                zs[B] = m
                            l2s = [x for x in CH.get((q, s, lam['L'], lam['R'], m, s1), []) if (lam[A], t, x) in T[A]]
                            if not l2s:
                                fail('no choice at %s pop %s' % (v, (m, s1)))
                            good = None
                            for l2 in l2s:
                                u = (q2, s1, l2, m) if d > 0 else (q2, s1, m, l2)
                                su, gu = ST[u]
                                if su == 'dead' or (st == 'imm' and su != 'imm'):
                                    continue
                                if su == 'imm' or gu + T[A][(lam[A], t, l2)] <= g + T[B][(m, s1, lam[B])]:
                                    good = l2
                                    break
                            if good is None:
                                fail('no good choice at %s' % (v,))
                            if not ann[A] and lam[A] != 0 and t == 0 and good in Z[A]:
                                pass
                            ann[A].append((t, lam[A], good))
                            q, s = q2, s1
                        runs += 1
nd = sum(1 for st, g in ST.values() if st == 'dead')
ni = sum(1 for st, g in ST.values() if st == 'imm')
print('OK code %d nL %d nR %d trans %d+%d dead %d imm %d runs %d' % (C['code'], N['L'], N['R'], len(T['L']), len(T['R']), nd, ni, runs))
