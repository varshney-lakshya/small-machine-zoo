#!/usr/bin/env python3
"""annot_cert.py -- certificates for URTMMeta/Annot.lean (T35): weights on a nondeterministic annotation of the
two half tapes.

A certificate file is JSON with the keys

  code              the machine (census encoding, 8 fields of 5 bits; see `decode` of ghost_cert.py)
  nL, nR            number of states of the left and of the right automaton; state 0 = "all blank so far"
  tL, tR            transitions [mu, s, lam, weight]: reading the symbol s in the state mu the automaton may go to
                    lam (far end -> head).  [0, 0, 0, 0] has to be there; no other transition enters 0; every
                    transition into a state other than 0 has weight >= 1
  iL, iR            [mu, s, lam]: the transition chosen for the first annotation, one for every (mu, s)
  nodes             [q, s, a, b, status, g]: status "dead", "imm" or "live" of the node (state, head symbol,
                    left state, right state) and its value g; a node that is not listed is live with g = 0
Other keys are ignored (the search writes zL, zR, choice and G; here zL = zR = [0] is required when present).

`convert` builds the tables of `NCert` (Annot.lean).  `valid` mirrors `NCert.Valid 1 U C`, including the
defaults of `List.getD`, for machines given as tuples of natural numbers with a direction in {-1, 0, 1} and tables
whose entries are natural numbers; it does not check these types itself.  A certificate accepted here is expected
to pass `decide +kernel`; the Lean kernel is the judge, this is the pre-check.

usage: annot_cert.py lean NAME CERT.json      Lean definitions NAME.U, NAME.C and the theorem
       annot_cert.py one CERT.json            OK / INVALID / MALFORMED and the sizes
Scope: a tool for single machines.  It does not claim anything about machines it was not run on.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # also under python3 -I
from ghost_cert import DIRS, bit, decode, getD, pr  # noqa: E402


def convert(J):
    """JSON -> the tables of NCert, or None if the file does not have the expected shape.

    The shape is narrower than what Lean accepts: at most 64 states per side and 64 machine states, weights and
    potentials below 2^16, no node listed twice.  A missing initial transition is read as "to state 0" (the default
    of the Lean table) and is then judged by `valid`.  So None means "not in the shape of this generator", not
    "no valid NCert exists"."""
    try:
        if J.get('zL', [0]) != [0] or J.get('zR', [0]) != [0]:
            return None
        C = {'nL': J['nL'], 'nR': J['nR']}
        wm = 0
        for X in 'LR':
            n = J['n' + X]
            if not (isinstance(n, int) and 1 <= n <= 64):
                return None
            t = [[[0] * n for _ in range(2)] for _ in range(n)]
            for m, s, lam, wt in J['t' + X]:
                if not all(isinstance(v, int) for v in (m, s, lam, wt)):
                    return None
                if not (0 <= m < n and s in (0, 1) and 0 <= lam < n and 0 <= wt < 1 << 16) or t[m][s][lam]:
                    return None
                t[m][s][lam] = wt + 1
                wm = max(wm, wt)
            ini = [[0, 0] for _ in range(n)]
            seen = set()
            for m, s, lam in J['i' + X]:
                if not all(isinstance(v, int) for v in (m, s, lam)):
                    return None
                if not (0 <= m < n and s in (0, 1) and 0 <= lam < n) or (m, s) in seen:
                    return None
                seen.add((m, s))
                ini[m][s] = lam
            reach = {0}
            while True:
                r2 = reach | {ini[m][s] for m in reach for s in (0, 1)}
                if r2 == reach:
                    break
                reach = r2
            C['t' + X], C['i' + X] = t, [tuple(x) for x in ini]
            C['o' + X] = [1 if m in reach else 0 for m in range(n)]
        qn = 1 + max([v[0] for v in J['nodes']] + [0])
        if qn > 64:
            return None
        tab = [[[[3] * C['nR'] for _ in range(C['nL'])] for _ in range(2)] for _ in range(qn)]
        gm = 0
        seen = set()
        for q, s, a, b, st, g in J['nodes']:
            if not all(isinstance(v, int) for v in (q, s, a, b, g)):
                return None
            if (q, s, a, b) in seen:
                return None
            seen.add((q, s, a, b))
            if not (q >= 0 and s in (0, 1) and 0 <= a < C['nL'] and 0 <= b < C['nR'] and 0 <= g < 1 << 16):
                return None
            if st not in ('dead', 'imm', 'live'):
                return None
            tab[q][s][a][b] = 2 if st == 'dead' else 1 if st == 'imm' else g + 3
            if st == 'live':
                gm = max(gm, g)
        C['tab'], C['wm'], C['gm'] = tab, wm, gm
        return C
    except (KeyError, TypeError, ValueError, IndexError):
        return None


def valid(U, C):
    """NCert.Valid 1 U C of Annot.lean."""
    nL, nR = C['nL'], C['nR']

    def tv(t, m, s, lam): return getD(getD(getD(t, m, []), s, []), lam, 0)
    def TL(m, s, lam): return tv(C['tL'], m, s, lam) != 0
    def TR(m, s, lam): return tv(C['tR'], m, s, lam) != 0
    def wL(m, s, lam): return max(tv(C['tL'], m, s, lam) - 1, 0)
    def wR(m, s, lam): return max(tv(C['tR'], m, s, lam) - 1, 0)
    def okL(a): return getD(C['oL'], a, 0) != 0
    def okR(a): return getD(C['oR'], a, 0) != 0
    def ent(q, s, a, b): return getD(getD(getD(getD(C['tab'], q, []), s, []), a, []), b, 0)
    def dead(*v): return ent(*v) == 2
    def imm(*v): return ent(*v) == 1
    def g(*v): return min(max(ent(*v) - 3, 0), C['gm'])

    # Deterministic U and the symbols
    for i, r1 in enumerate(U):
        for r2 in U[i + 1:]:
            if r1[0] == r2[0] and r1[1] == r2[1] and r1 != r2:
                return False
    if not all(r[1] in (0, 1) and r[2] in (0, 1) for r in U):
        return False

    def tabok(n, t):
        return len(t) <= n and all(len(getD(getD(t, m, []), s, [])) <= n for m in range(n) for s in range(2))

    def autb(n, T, w, ini):
        if not (0 < n and T(0, 0, 0) and w(0, 0, 0) == 0):
            return False
        for m in range(n):
            for s in range(2):
                for lam in range(n):
                    if T(m, s, lam):
                        if lam == 0 and not (m == 0 and s == 0):
                            return False
                        if w(m, s, lam) > C['wm'] or (lam != 0 and w(m, s, lam) < 1):
                            return False
                if not T(m, s, pr(ini, m, s)):
                    return False
        return True

    def okcl(n, ini, ok):
        return ok(0) and all(ok(pr(ini, m, s)) for m in range(n) for s in range(2) if ok(m))

    if not (tabok(nL, C['tL']) and tabok(nR, C['tR'])):
        return False
    if not (autb(nL, TL, wL, C['iL']) and autb(nR, TR, wR, C['iR'])):
        return False

    def edge(v, u, gain, loss):
        if dead(*u):
            return False
        if imm(*v) and not imm(*u):
            return False
        return imm(*u) or g(*u) + gain <= g(*v) + loss

    for p, s, t, d, q in U:
        bs, bt = bit(s), bit(t)
        for a in range(nL):
            for b in range(nR):
                v = (p, bs, a, b)
                if dead(*v):
                    continue
                if d == 0:
                    if not edge(v, (q, bt, a, b), 0, 0):
                        return False
                elif d > 0:
                    for m in range(nR):
                        for s1 in range(2):
                            if TR(m, s1, b) and not any(
                                    TL(a, bt, l2) and edge(v, (q, s1, l2, m), wL(a, bt, l2), wR(m, s1, b))
                                    for l2 in range(nL)):
                                return False
                else:
                    for m in range(nL):
                        for s1 in range(2):
                            if TL(m, s1, a) and not any(
                                    TR(b, bt, l2) and edge(v, (q, s1, m, l2), wR(b, bt, l2), wL(m, s1, a))
                                    for l2 in range(nR)):
                                return False
    rules = {(r[0], r[1]) for r in U}
    for q in range(len(C['tab'])):
        for s in range(2):
            for a in range(nL):
                for b in range(nR):
                    if imm(q, s, a, b) and (q, s) not in rules:
                        return False
                    if okL(a) and okR(b) and dead(q, s, a, b):
                        return False
    return okcl(nL, C['iL'], okL) and okcl(nR, C['iR'], okR)


def certify(path):
    try:
        J = json.load(open(path))
    except (OSError, ValueError):
        return 'MALFORMED', None, None
    if not isinstance(J, dict) or not isinstance(J.get('code'), int):
        return 'MALFORMED', None, None
    U = decode(J['code'])
    C = convert(J)
    if U is None or C is None:
        return 'MALFORMED', None, None
    return ('OK' if valid(U, C) else 'INVALID'), J['code'], C


def lean_defs(name, code, C):
    U = decode(code)
    quints = ', '.join('⟨%d, %d, %d, .%s, %d⟩' % (p, s, t, DIRS[d], q) for p, s, t, d, q in U)

    def pairs(xs):
        return '[' + ', '.join('(%d, %d)' % x for x in xs) + ']'

    def nest(x):
        return '[' + ', '.join(nest(y) for y in x) + ']' if isinstance(x, list) else str(x)
    out = ['def %s.U : List Quint :=\n  [%s]' % (name, quints),
           'def %s.C : NCert :=\n  { nL := %d, nR := %d, wm := %d, gm := %d,' %
           (name, C['nL'], C['nR'], C['wm'], C['gm'])]
    for f in ('tL', 'tR'):
        out.append('    %s := %s,' % (f, nest(C[f])))
    for f in ('iL', 'iR'):
        out.append('    %s := %s,' % (f, pairs(C[f])))
    for f in ('oL', 'oR'):
        out.append('    %s := %s,' % (f, nest(C[f])))
    out.append('    tab := %s }' % nest(C['tab']))
    return '\n'.join(out)


def lean(name, code, C):
    return (lean_defs(name, code, C) + '\n'
            'theorem %s.not_universal : ¬ IsUTMStrict %s.U :=\n'
            '  no_URTMStrict_ncert (σ := 1) (C := %s.C) (by decide +kernel)\n' % (name, name, name))


def main(argv):
    if len(argv) == 4 and argv[1] == 'lean':
        st, code, C = certify(argv[3])
        if st != 'OK':
            print(st, file=sys.stderr)
            return 1
        print(lean(argv[2], code, C))
        return 0
    if len(argv) == 3 and argv[1] == 'one':
        st, code, C = certify(argv[2])
        print(st if C is None else '%s code %d nL %d nR %d wm %d gm %d' %
              (st, code, C['nL'], C['nR'], C['wm'], C['gm']))
        return 0 if st == 'OK' else 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
