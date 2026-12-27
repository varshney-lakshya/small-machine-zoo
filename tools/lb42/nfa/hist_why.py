"""hist_why.py CODE DFA.txt RULE -- why the linear program of hist_cert.py is infeasible: a smallest circulation of
abstract steps in which no kind of cell is consumed and some kind of cell is produced (experiment, layer 3)."""
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import hist_cert as H


def why(code, DF, rule):
    U, dof, N, CAN, t, ini, alive, steps, names = H.build(code, DF, rule)

    def isc(v):
        return (v[0], v[1], dof['L'][v[2]], dof['R'][v[3]]) in CAN
    gi = {v: i for i, v in enumerate(sorted(x for x in alive if isc(x)))}
    wi = {}
    for X in 'LR':
        for k in sorted(t[X]):
            if k[2] != 0:
                wi[(X,) + k] = len(wi)
    rows = []
    for (v, m, s1), (l2, u) in steps.items():
        if not (isc(v) and isc(u)):
            continue
        q, s, a, r = v
        tt, d, q2 = U[(q, s)]
        A, B = ('L', 'R') if d > 0 else ('R', 'L')
        la, lb = (a, r) if d > 0 else (r, a)
        rows.append((v, u, (A, la, tt, l2), (B, m, s1, lb)))
    n = len(rows)
    # variables: lambda_i >= 0.  node balance: sum over rows (+1 at u, -1 at v) = 0.  weights: pushes - pops >= 0,
    # total >= 1.  minimise sum lambda
    Aeq = lil_matrix((len(gi), n))
    Aw = lil_matrix((len(wi) + 1, n))
    for i, (v, u, push, pop) in enumerate(rows):
        Aeq[gi[u], i] += 1
        Aeq[gi[v], i] -= 1
        if push in wi:
            Aw[wi[push], i] -= 1
            Aw[len(wi), i] -= 1
        if pop in wi:
            Aw[wi[pop], i] += 1
            Aw[len(wi), i] += 1
    b = np.zeros(len(wi) + 1)
    b[-1] = -1
    res = linprog(np.ones(n), A_ub=Aw.tocsr(), b_ub=b, A_eq=Aeq.tocsr(), b_eq=np.zeros(len(gi)),
                  bounds=[(0, None)] * n, method='highs')
    if res.status != 0:
        print('no circulation found:', res.message)
        return
    lam = res.x
    use = [(lam[i], rows[i]) for i in range(n) if lam[i] > 1e-7]
    print('circulation with %d steps, total %.2f' % (len(use), sum(x for x, _ in use)))

    def nm(X, m):
        return '%s%d.%d' % (X, dof[X][m], m)
    net = {}
    for x, (v, u, push, pop) in use:
        if push in wi:
            net[push] = net.get(push, 0) + x
        if pop in wi:
            net[pop] = net.get(pop, 0) - x
    # print as walks
    out = {}
    for x, (v, u, push, pop) in use:
        out.setdefault(v, []).append([x, u, push, pop])
    start = min(out)
    seen = 0
    while out and seen < 400:
        v = start if start in out else min(out)
        line = []
        while v in out and out[v]:
            e = out[v][0]
            x, u, push, pop = e
            line.append('q%d s%d %s %s --[pop %s-%d->%s, push %s-%d->%s] (x%.2f)' % (
                v[0], v[1], nm('L', v[2]), nm('R', v[3]), nm(pop[0], pop[1]), pop[2], nm(pop[0], pop[3]),
                nm(push[0], push[1]), push[2], nm(push[0], push[3]), x))
            out[v].pop(0)
            if not out[v]:
                del out[v]
            v = u
            seen += 1
            if seen >= 400:
                break
        print('\n'.join(line))
        print('  -> q%d s%d %s %s' % (v[0], v[1], nm('L', v[2]), nm('R', v[3])))
    print('net production of cells (pushes - pops):')
    for k, x in sorted(net.items()):
        if abs(x) > 1e-7:
            print('  %s -%d-> %s : %+.2f' % (nm(k[0], k[1]), k[2], nm(k[0], k[3]), x))


if __name__ == '__main__':
    why(int(sys.argv[1]), H.load_dfas(sys.argv[2]), sys.argv[3])
