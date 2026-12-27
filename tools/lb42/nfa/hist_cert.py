"""hist_cert.py -- annotated certificates (the T35 shape) from a fixed labelling rule (experiment, layer 3).

  hist_cert.py CODE DFA.txt RULE OUT.json

The labels of the tape cells are not searched: a cell that the machine leaves gets a label computed by RULE from the
step that leaves it, and a cell that was never visited has label 0.  With the labels fixed, the transitions of the
two automata and the set of abstract nodes are a least fixed point, and the weights and the potential are a linear
program (scipy, HiGHS).  The result has the format of cp_g.py and must be checked by nfa_check.py.

RULE = ctx:KB:KA:D, see rule_fn.
"""
import json
import sys
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix


def decode(code):
    U = {}
    for i in range(8):
        c = (code >> (5 * (7 - i))) & 31
        if c:
            c -= 1
            U[(i >> 1, i & 1)] = ((c % 6) // 3, c % 3 - 1, c // 6)
    return U


def load_dfas(path):
    toks = open(path).read().split()
    p, out = 0, {}
    for X in 'LR':
        n = int(toks[p])
        p += 1
        out[X] = [(int(toks[p + 2 * i]), int(toks[p + 2 * i + 1])) for i in range(n)]
        p += 2 * n
    return out


def can_set(U, DF):
    dL, dR = DF['L'], DF['R']
    pred = {X: [[] for _ in DF[X]] for X in 'LR'}
    for X in 'LR':
        for i, d in enumerate(DF[X]):
            for s in (0, 1):
                pred[X][d[s]].append((s, i))
    succ = {}
    for q in range(4):
        for s in (0, 1):
            for a in range(len(dL)):
                for r in range(len(dR)):
                    v = (q, s, a, r)
                    if (q, s) not in U:
                        succ[v] = None
                        continue
                    t, d, q2 = U[(q, s)]
                    if d > 0:
                        succ[v] = [(q2, s1, dL[a][t], r1) for s1, r1 in pred['R'][r]]
                    else:
                        succ[v] = [(q2, s1, l1, dR[r][t]) for s1, l1 in pred['L'][a]]
    can = {v for v in succ if succ[v] is None}
    rp = {}
    for v, S in succ.items():
        for u in S or ():
            rp.setdefault(u, []).append(v)
    st = list(can)
    while st:
        u = st.pop()
        for v in rp.get(u, ()):
            if v not in can:
                can.add(v)
                st.append(v)
    return can


def trunc(lab, k):
    """a label is 'U' (never visited) or (q, s, d, sub_b, sub_a); keep k levels"""
    if lab == 'U' or lab is None:
        return lab
    if k <= 0:
        return None
    return lab[:3] + (trunc(lab[3], k - 1), trunc(lab[4], k - 1))


def rule_fn(name):
    """name = ctx:KB:KA:D -- the label of the cell that is left is (q, s, d, trunc(label uncovered, KB),
    trunc(label on top of the stack pushed on, KA)); d is the DFA state of the uncovered side when D = 1, of both
    sides when D = 2, nothing when D = 0"""
    _, kb, ka, dd = name.split(':')
    kb, ka, dd = int(kb), int(ka), int(dd)

    def f(q, s, da, la, db, lb):
        d = None if dd == 0 else db if dd == 1 else (da, db)
        return (q, s, d, trunc(lb, kb), trunc(la, ka))
    return f


def build(code, DF, rule, cls=None):
    cls = cls or {}
    U = decode(code)
    f = rule_fn(rule)
    CAN = can_set(U, DF)
    ids = {X: {} for X in 'LR'}           # (d, label) -> state number
    names = {X: [] for X in 'LR'}

    def sid(X, d, lab):
        k = (d, lab)
        if k not in ids[X]:
            ids[X][k] = len(names[X])
            names[X].append(k)
        return ids[X][k]
    t = {X: set() for X in 'LR'}          # (m, s, lam)
    into = {X: {} for X in 'LR'}          # lam -> list of (m, s)
    ini = {X: [] for X in 'LR'}
    for X in 'LR':
        for d in range(len(DF[X])):
            sid(X, d, 'U')
        for d in range(len(DF[X])):
            for s in (0, 1):
                k = (d, s, DF[X][d][s])
                t[X].add(k)
                into[X].setdefault(k[2], []).append((k[0], k[1]))
                ini[X].append(list(k))
    alive, steps = set(), {}
    alive.update((q, s, a, r) for q in range(4) for s in (0, 1) for a in range(len(DF['L'])) for r in range(len(DF['R'])))
    while True:
        changed = False
        for v in list(alive):
            q, s, a, r = v
            if (q, s) not in U:
                continue
            tt, d, q2 = U[(q, s)]
            A, B = ('L', 'R') if d > 0 else ('R', 'L')
            la, lb = (a, r) if d > 0 else (r, a)
            for (m, s1) in list(into[B].get(lb, ())):
                if (v, m, s1) in steps:
                    continue
                da, xa = names[A][la]
                db, xb = names[B][lb]
                lab = f(q, s, da, xa, db, xb)
                lab = cls.get((A, lab), lab)
                l2 = sid(A, DF[A][da][tt], lab)
                push = (la, tt, l2)
                if push not in t[A]:
                    t[A].add(push)
                    into[A].setdefault(l2, []).append((la, tt))
                u = (q2, s1, l2, m) if d > 0 else (q2, s1, m, l2)
                steps[(v, m, s1)] = (l2, u)
                alive.add(u)
                changed = True
            if len(alive) > 400000:
                raise SystemExit('too many nodes')
        if not changed:
            break
    # the initial annotation must be defined on every state and be a transition.  Where a state has no transition
    # for a symbol, add one into a state 'J' that is never on top of a stack of a node in use (so it adds no
    # obligation); the J states are closed under the DFA.
    for X in 'LR':
        m = 0
        while m < len(names[X]):
            have = {(a, s) for (a, s, lam) in t[X]}
            for s in (0, 1):
                if (m, s) not in have:
                    lam = sid(X, DF[X][names[X][m][0]][s], 'J')
                    t[X].add((m, s, lam))
            m += 1
    for X in 'LR':
        done = {(k[0], k[1]) for k in ini[X]}
        for (m, s, lam) in sorted(t[X]):
            if (m, s) not in done:
                done.add((m, s))
                ini[X].append([m, s, lam])
    N = {X: len(names[X]) for X in 'LR'}
    dof = {X: [k[0] for k in names[X]] for X in 'LR'}
    return U, dof, N, CAN, t, ini, alive, steps, names


def solve(code, DF, rule, out=None, verbose=True, cls=None):
    U, dof, N, CAN, t, ini, alive, steps, names = build(code, DF, rule, cls)

    def isc(v):
        return (v[0], v[1], dof['L'][v[2]], dof['R'][v[3]]) in CAN
    gi = {v: i for i, v in enumerate(sorted(x for x in alive if isc(x)))}
    wi = {}
    for X in 'LR':
        for k in sorted(t[X]):
            if k[2] != 0:
                wi[(X,) + k] = len(gi) + len(wi)
    nv = len(gi) + len(wi)
    rows = []
    for (v, m, s1), (l2, u) in steps.items():
        if not (isc(v) and isc(u)):
            assert isc(v) or not isc(u)
            continue
        q, s, a, r = v
        tt, d, q2 = U[(q, s)]
        A, B = ('L', 'R') if d > 0 else ('R', 'L')
        la, lb = (a, r) if d > 0 else (r, a)
        rows.append((gi[u], gi[v], wi.get((A, la, tt, l2)), wi.get((B, m, s1, lb))))
    if verbose:
        print('code %d rule %s states %d %d transitions %d %d alive %d (live %d) steps %d constraints %d' % (
            code, rule, N['L'], N['R'], len(t['L']), len(t['R']), len(alive), len(gi), len(steps), len(rows)), flush=True)
    A_ub = lil_matrix((len(rows), nv))
    for i, (u, v, wp, wq) in enumerate(rows):
        A_ub[i, u] += 1
        A_ub[i, v] -= 1
        if wp is not None:
            A_ub[i, wp] += 1
        if wq is not None:
            A_ub[i, wq] -= 1
    c = np.zeros(nv)
    c[len(gi):] = 1.0
    bounds = [(0, None)] * len(gi) + [(1, None)] * len(wi)
    res = linprog(c, A_ub=A_ub.tocsr(), b_ub=np.zeros(len(rows)), bounds=bounds, method='highs')
    if verbose:
        print('LP status %d %s' % (res.status, res.message.split('.')[0]), flush=True)
    if res.status != 0:
        return None
    x = [Fraction(float(z)).limit_denominator(48) for z in res.x]
    den = 1
    for z in x:
        den = den * z.denominator // np.gcd(den, z.denominator)
    xi = [int(z * den) for z in x]
    bad = sum(1 for (u, v, wp, wq) in rows
              if xi[u] + (xi[wp] if wp is not None else 0) > xi[v] + (xi[wq] if wq is not None else 0))
    wmax = max(xi[len(gi):])
    gmax = max(xi[:len(gi)]) if gi else 0
    if verbose:
        print('integer solution: denominator %d max weight %d max g %d violated %d' % (den, wmax, gmax, bad), flush=True)
    if bad:
        return None
    C = {'code': code, 'nL': N['L'], 'nR': N['R'], 'G': gmax, 'zL': [0], 'zR': [0]}
    for X in 'LR':
        C['t' + X] = [[k[0], k[1], k[2], 0 if k[2] == 0 else xi[wi[(X,) + k]]] for k in sorted(t[X])]
        C['i' + X] = sorted(ini[X])
    nodes = []
    for q in range(4):
        for s in (0, 1):
            for a in range(N['L']):
                for r in range(N['R']):
                    v = (q, s, a, r)
                    if v not in alive:
                        nodes.append([q, s, a, r, 'dead', 0])
                    elif isc(v):
                        nodes.append([q, s, a, r, 'live', xi[gi[v]]])
                    else:
                        nodes.append([q, s, a, r, 'imm', 0])
    C['nodes'] = nodes
    C['choice'] = [list(v) + [m, s1, l2] for (v, m, s1), (l2, u) in steps.items()]
    C['_labels'] = {X: [k[1] for k in names[X]] for X in 'LR'}
    C['_alive'] = len(alive)
    if out:
        json.dump({k: v for k, v in C.items() if not k.startswith('_')}, open(out, 'w'))
    return C


if __name__ == '__main__':
    code, DF, rule = int(sys.argv[1]), load_dfas(sys.argv[2]), sys.argv[3]
    C = solve(code, DF, rule, sys.argv[4] if len(sys.argv) > 4 else None)
    sys.exit(0 if C else 20)
