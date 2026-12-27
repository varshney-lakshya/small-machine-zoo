"""cp_g.py -- the search of sat_g.py (annotated certificate guided by a pair of DFAs, variant Z = {0}) written for
OR-Tools CP-SAT (experiment, layer 3; the output is checked by nfa_check.py and by annot_cert.py).

  cp_g.py CODE DFA.txt K G W OUT.json [SECONDS [WORKERS]] [--hint CERT.json]

--hint: a certificate with the same numbers of states (for a similar machine); its values are given to the solver
as a starting point (AddHint), nothing is assumed about them.

The model is the one of sat_g.py (see its header), with integer weights and potentials instead of a unary encoding
and with only the transitions that follow the DFAs:

  states of a side : (d, x), d a DFA state, x < K, numbered d * K + x; state 0 = (0, 0) is the blank state
  transitions      : (d, x) -s-> (delta(d, s), y); into 0 only 0 -0-> 0 (weight 0); every other weight is 1..W
  nodes            : (q, s, l, r); a node whose DFA components cannot reach a node without a rule is imm or dead,
                     the other nodes are live (g in 0..G) or dead
  step             : v not dead, for every transition into the state of the side that loses a cell there is a
                     transition from the state of the other side on the written symbol such that the target u is
                     not dead and (u is imm, or g(u) + w(push) <= g(v) + w(pop))
  start            : a deterministic choice ini of transitions; the states reached from 0 by ini on both sides give
                     nodes that are not dead

exit 0 = certificate written, 20 = infeasible (not a proof: CP-SAT gives no log here), 30 = time limit
"""
# ruff: noqa: E741
import json
import os
import sys
import time

from ortools.sat.python import cp_model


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
    """the nodes of the DFA summaries from which a node without a rule can be reached"""
    dL, dR = DF['L'], DF['R']
    pred = {X: [[] for _ in DF[X]] for X in 'LR'}
    for X in 'LR':
        for i, d in enumerate(DF[X]):
            for s in (0, 1):
                pred[X][d[s]].append((s, i))
    succ = {}
    for q in range(4):
        for s in (0, 1):
            for l in range(len(dL)):
                for r in range(len(dR)):
                    v = (q, s, l, r)
                    if (q, s) not in U:
                        succ[v] = None
                        continue
                    t, d, q2 = U[(q, s)]
                    if d == 0:
                        succ[v] = [(q2, t, l, r)]
                    elif d > 0:
                        succ[v] = [(q2, s1, dL[l][t], r1) for s1, r1 in pred['R'][r]]
                    else:
                        succ[v] = [(q2, s1, l1, dR[r][t]) for s1, l1 in pred['L'][l]]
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


def main(argv):
    code, K, G, W, out = int(argv[1]), int(argv[3]), int(argv[4]), int(argv[5]), argv[6]
    pos = [a for a in argv[7:] if not a.startswith('--') and not a.endswith('.json')]
    secs = float(pos[0]) if len(pos) > 0 else 60.0
    workers = int(pos[1]) if len(pos) > 1 else 8
    U = decode(code)
    DF = load_dfas(argv[2])
    for X in 'LR':
        for d, row in enumerate(DF[X]):
            for s in (0, 1):
                assert (row[s] == 0) == (d == 0 and s == 0), 'state 0 must be entered by (0, blank) only'
    CAN = can_set(U, DF)
    N = {X: len(DF[X]) * K for X in 'LR'}
    M = cp_model.CpModel()
    t, w, ini, reach, into = {}, {}, {}, {}, {}
    for X in 'LR':
        n = N[X]
        into[X] = [[] for _ in range(n)]
        reach[X] = [M.NewBoolVar('reach%s%d' % (X, m)) for m in range(n)]
        M.Add(reach[X][0] == 1)
        for m in range(n):
            for s in (0, 1):
                d2 = DF[X][m // K][s]
                tg = [0] if (m == 0 and s == 0) else [d2 * K + y for y in range(K) if d2 * K + y != 0]
                # (0, x) -0-> (0, y): never into state 0 except from state 0
                if m == 0 and s == 0:
                    tg = [y for y in range(K)]
                iv = []
                for lam in tg:
                    key = (X, m, s, lam)
                    t[key] = M.NewBoolVar('t%s_%d_%d_%d' % key)
                    if lam == 0:
                        w[key] = 0
                    else:
                        w[key] = M.NewIntVar(1, W, 'w%s_%d_%d_%d' % key)
                    ini[key] = M.NewBoolVar('i%s_%d_%d_%d' % key)
                    M.AddImplication(ini[key], t[key])
                    M.AddBoolOr([reach[X][m].Not(), ini[key].Not(), reach[X][lam]])
                    into[X][lam].append((m, s))
                    iv.append(ini[key])
                M.AddExactlyOne(iv)
        M.Add(t[(X, 0, 0, 0)] == 1)
        M.Add(ini[(X, 0, 0, 0)] == 1)
    nodes = [(q, s, l, r) for q in range(4) for s in (0, 1) for l in range(N['L']) for r in range(N['R'])]
    is_can = {v: (v[0], v[1], v[2] // K, v[3] // K) in CAN for v in nodes}
    dead = {v: M.NewBoolVar('dead_%d_%d_%d_%d' % v) for v in nodes}
    g = {v: (M.NewIntVar(0, G, 'g_%d_%d_%d_%d' % v) if is_can[v] else None) for v in nodes}
    for v in nodes:
        q, s, l, r = v
        M.AddBoolOr([reach['L'][l].Not(), reach['R'][r].Not(), dead[v].Not()])
    ch = {}
    for v in nodes:
        q, s, l, r = v
        if (q, s) not in U:
            continue
        tt, d, q2 = U[(q, s)]
        if d == 0:
            u = (q2, tt, l, r)
            M.AddImplication(dead[u], dead[v])
            if is_can[v] and is_can[u]:
                M.Add(g[u] <= g[v]).OnlyEnforceIf(dead[v].Not())
            continue
        A, B = ('L', 'R') if d > 0 else ('R', 'L')
        la, lb = (l, r) if d > 0 else (r, l)
        pushes = [k[3] for k in t if k[0] == A and k[1] == la and k[2] == tt]
        for (m, s1) in into[B][lb]:
            pop = (B, m, s1, lb)
            cs = []
            for l2 in pushes:
                push = (A, la, tt, l2)
                u = (q2, s1, l2, m) if d > 0 else (q2, s1, m, l2)
                c = M.NewBoolVar('')
                ch[(v, m, s1, l2)] = c
                cs.append(c)
                M.AddImplication(c, t[push])
                M.AddImplication(c, dead[u].Not())
                if is_can[v]:
                    if is_can[u]:
                        M.Add(g[u] + w[push] <= g[v] + w[pop]).OnlyEnforceIf(c)
                else:
                    assert not is_can[u]
            M.AddBoolOr([dead[v], t[pop].Not()] + cs)
    if '--hint' in argv:
        H = json.load(open(argv[argv.index('--hint') + 1]))
        if H['nL'] == N['L'] and H['nR'] == N['R']:
            nh = 0
            for X in 'LR':
                ht = {(X, m, s2, lam): wt for m, s2, lam, wt in H['t' + X]}
                hi = {(X, m, s2, lam) for m, s2, lam in H['i' + X]}
                for key in t:
                    if key[0] != X:
                        continue
                    M.AddHint(t[key], 1 if key in ht else 0)
                    M.AddHint(ini[key], 1 if key in hi else 0)
                    if key in ht and key[3] != 0 and 1 <= ht[key] <= W:
                        M.AddHint(w[key], ht[key])
                    nh += 1
            for q, s2, l2, r2, st, gv in H['nodes']:
                v = (q, s2, l2, r2)
                if v in dead:
                    M.AddHint(dead[v], 1 if st == 'dead' else 0)
                    if g[v] is not None and st == 'live':
                        M.AddHint(g[v], min(gv, G))
            print('hint: %d transitions, %d nodes' % (nh, len(H['nodes'])), flush=True)
        else:
            print('hint ignored: the numbers of states differ', flush=True)
    S = cp_model.CpSolver()
    S.parameters.max_time_in_seconds = secs
    S.parameters.num_workers = workers
    if os.environ.get('CP_SEED'):
        S.parameters.random_seed = int(os.environ['CP_SEED'])
    t0 = time.time()
    st = S.Solve(M)
    el = time.time() - t0
    name = S.StatusName(st)
    print('code %d K %d G %d W %d states %d %d nodes %d choices %d status %s %.0fs' % (
        code, K, G, W, N['L'], N['R'], len(nodes), len(ch), name, el), flush=True)
    if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return 20 if st == cp_model.INFEASIBLE else 30
    C = {'code': code, 'nL': N['L'], 'nR': N['R'], 'G': G, 'zL': [0], 'zR': [0]}
    for X in 'LR':
        C['t' + X] = [[k[1], k[2], k[3], 0 if k[3] == 0 else S.Value(w[k])] for k in sorted(t)
                      if k[0] == X and S.Value(t[k])]
        C['i' + X] = [[k[1], k[2], k[3]] for k in sorted(ini) if k[0] == X and S.Value(ini[k])]
    C['nodes'] = [[q, s, l, r, 'dead' if S.Value(dead[(q, s, l, r)]) else 'live' if is_can[(q, s, l, r)] else 'imm',
                   S.Value(g[(q, s, l, r)]) if is_can[(q, s, l, r)] and not S.Value(dead[(q, s, l, r)]) else 0]
                  for (q, s, l, r) in nodes]
    C['choice'] = [list(v) + [m, s1, l2] for (v, m, s1, l2), x in ch.items() if S.Value(x)]
    json.dump(C, open(out, 'w'))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
