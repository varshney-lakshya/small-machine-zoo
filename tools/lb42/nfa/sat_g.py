"""sat_g.py -- sat_n.py guided by a pair of DFAs (see the block "guide" below)
(variant Z = {0}) -- SAT search for an "annotated" weighted certificate (experiment, layer 3).

Each half tape carries a run of a nondeterministic automaton (far end -> head).  A transition mu -s-> lam has a
weight: 0 exactly when s = 0 and mu, lam are both "blank" states (the set Z, 0 in Z), otherwise 1..W.  Transitions
into Z come only from Z (so weight-0 cells are a block of blanks at the far end), and every Z state has a
predecessor in Z on 0 (the implicit blank tail).  A node is (q, s, lamL, lamR): dead, imm, or live with g in 0..G.

  start : a deterministic sub-automaton i (i subset of t) reaches a set of states from 0; every node whose two
          states are reached is not dead.
  step  : v not dead with rule (t, d, q2).  d = stay: u = (q2, t, lamL, lamR) is not dead, imm(v) -> imm(u),
          imm(u) or g(u) <= g(v).  d = right: for every transition mu -s1-> lamR of the right automaton (the
          popped cell) there is a transition lamL -t-> lam2 of the left automaton (the pushed cell, the choice may
          depend on v, mu, s1) such that u = (q2, s1, lam2, mu) is not dead, imm(v) -> imm(u), and
          imm(u) or g(u) + w(push) <= g(v) + w(pop).  d = left: mirrored.
  halt  : a node without a rule is not imm.

Then for the run from any configuration there is an annotation along which Phi = sum of weights + g does not
increase until the run enters imm; imm is closed and has no halting node; Phi bounds the span of the tape.
usage: sat_g.py CODE DFA.txt K G W out.cnf | sat_g.py CODE DFA.txt K G W --decode model.txt

guide: DFA.txt holds a left and a right DFA (dfa_ih format: n, then n lines "d0 d1"; state 0 = blank half tape).
The states of the annotation automaton on a side are pairs (d, x), d a DFA state and x < K, numbered d * K + x; a
transition (d, x) -s-> (d2, x2) is allowed only if d2 = delta(d, s).  A node whose DFA components cannot reach a
node without a rule (in the graph of the DFA summaries, as in lp_w.py) is imm; the other nodes are not imm.
So only the K-fold refinement, the weights, the values g and the dead nodes are searched.
"""
# ruff: noqa: E401, E701, E702, E741
import sys, json
def decode(code):
    U = {}
    for i in range(8):
        c = (code >> (5 * (7 - i))) & 31
        if c:
            c -= 1; U[(i >> 1, i & 1)] = ((c % 6) // 3, c % 3 - 1, c // 6)
    return U
code = int(sys.argv[1]); KX = int(sys.argv[3]); G = int(sys.argv[4]); W = int(sys.argv[5])
U = decode(code)
_t = open(sys.argv[2]).read().split(); _p = 0; DF = {}
for X in 'LR':
    _n = int(_t[_p]); _p += 1
    DF[X] = [(int(_t[_p + 2 * i]), int(_t[_p + 2 * i + 1])) for i in range(_n)]; _p += 2 * _n
nL = len(DF['L']) * KX; nR = len(DF['R']) * KX
def can_set():
    dL, dR = DF['L'], DF['R']
    pred = {X: [[] for _ in DF[X]] for X in 'LR'}
    for X in 'LR':
        for i, d in enumerate(DF[X]):
            for s in (0, 1): pred[X][d[s]].append((s, i))
    succ = {}
    for q in range(4):
        for s in (0, 1):
            for l in range(len(dL)):
                for r in range(len(dR)):
                    v = (q, s, l, r)
                    if (q, s) not in U: succ[v] = None; continue
                    t, d, q2 = U[(q, s)]
                    if d == 0: succ[v] = [(q2, t, l, r)]
                    elif d > 0: succ[v] = [(q2, s1, dL[l][t], r1) for s1, r1 in pred['R'][r]]
                    else: succ[v] = [(q2, s1, l1, dR[r][t]) for s1, l1 in pred['L'][l]]
    can = {v for v in succ if succ[v] is None}; rp = {}
    for v, S in succ.items():
        for u in S or (): rp.setdefault(u, []).append(v)
    st = list(can)
    while st:
        u = st.pop()
        for v in rp.get(u, ()):
            if v not in can: can.add(v); st.append(v)
    return can
CAN = can_set()
nv = 0
def new():
    global nv; nv += 1; return nv
N = {'L': nL, 'R': nR}
t = {X: [[[new() for _ in range(N[X])] for s in (0, 1)] for m in range(N[X])] for X in 'LR'}
w = {X: [[[[new() for _ in range(W + 1)] for _ in range(N[X])] for s in (0, 1)] for m in range(N[X])] for X in 'LR'}
ini = {X: [[[new() for _ in range(N[X])] for s in (0, 1)] for m in range(N[X])] for X in 'LR'}
z = {X: [new() for _ in range(N[X])] for X in 'LR'}
reach = {X: [new() for _ in range(N[X])] for X in 'LR'}
zz = {X: [[new() for _ in range(N[X])] for m in range(N[X])] for X in 'LR'}   # z[m] and z[l] and t[m][0][l]
nodes = [(q, s, l, r) for q in range(4) for s in (0, 1) for l in range(nL) for r in range(nR)]
dead = {v: new() for v in nodes}
imm = {v: new() for v in nodes}
ge = {v: [None] + [new() for _ in range(G)] for v in nodes}
ch = {}
for v in nodes:
    q, s, l, r = v
    if (q, s) not in U or U[(q, s)][1] == 0: continue
    d = U[(q, s)][1]
    for m in range(nR if d > 0 else nL):
        for s1 in (0, 1):
            for l2 in range(nL if d > 0 else nR): ch[(v, m, s1, l2)] = new()
if sys.argv[6] == '--decode':
    pos = set()
    for line in open(sys.argv[7]):
        if line.startswith('v'): pos.update(int(x) for x in line.split()[1:] if int(x) > 0)
    C = {'code': code, 'nL': nL, 'nR': nR, 'G': G}
    for X in 'LR':
        C['t' + X] = [[m, s, l, next(a for a in range(W + 1) if w[X][m][s][l][a] in pos)]
                      for m in range(N[X]) for s in (0, 1) for l in range(N[X]) if t[X][m][s][l] in pos]
        C['i' + X] = [[m, s, next(l for l in range(N[X]) if ini[X][m][s][l] in pos)] for m in range(N[X]) for s in (0, 1)]
        C['z' + X] = [m for m in range(N[X]) if z[X][m] in pos]
    C['nodes'] = [[q, s, l, r, 'dead' if dead[(q, s, l, r)] in pos else 'imm' if imm[(q, s, l, r)] in pos else 'live',
                   sum(1 for k in range(1, G + 1) if ge[(q, s, l, r)][k] in pos)] for (q, s, l, r) in nodes]
    C['choice'] = [list(v) + [m, s1, l2] for (v, m, s1, l2), x in ch.items() if x in pos]
    print(json.dumps(C)); sys.exit()
cl = []
for X in 'LR':
    n = N[X]
    cl.append([t[X][0][0][0]]); cl.append([z[X][0]]); cl.append([reach[X][0]]); cl.append([ini[X][0][0][0]])
    for m in range(1, n): cl.append([-z[X][m]])      # this variant: 0 is the only blank state
    for m in range(n):
        for s in (0, 1):
            cl.append(ini[X][m][s][:])
            for a in range(n):
                for b in range(a + 1, n): cl.append([-ini[X][m][s][a], -ini[X][m][s][b]])
            for l in range(n):
                cl.append([-ini[X][m][s][l], t[X][m][s][l]])
                cl.append([-reach[X][m], -ini[X][m][s][l], reach[X][l]])
                ww = w[X][m][s][l]
                cl.append(ww[:])
                for a in range(W + 1):
                    for b in range(a + 1, W + 1): cl.append([-ww[a], -ww[b]])
                if s == 1:
                    cl.append([-ww[0]]); cl.append([-t[X][m][1][l], -z[X][l]])
                else:
                    cl.append([-ww[0], z[X][m]]); cl.append([-ww[0], z[X][l]]); cl.append([-z[X][m], -z[X][l], ww[0]])
                    cl.append([-t[X][m][0][l], -z[X][l], z[X][m]])
                    y = zz[X][m][l]
                    cl.append([-y, z[X][m]]); cl.append([-y, t[X][m][0][l]])
    for l in range(n): cl.append([-z[X][l]] + [zz[X][m][l] for m in range(n)])
for v in nodes:
    cl.append([-imm[v], -dead[v]])
    for k in range(1, G): cl.append([-ge[v][k + 1], ge[v][k]])
    q, s, l, r = v
    cl.append([-reach['L'][l], -reach['R'][r], -dead[v]])
def link(cond, v, u, hw):
    base = cond + [imm[u]]
    for k in range(0, G + 1):
        j = k + hw
        if j <= 0: continue
        ante = [] if k == 0 else [-ge[u][k]]
        cl.append(base + ante if j > G else base + ante + [ge[v][j]])
for v in nodes:
    q, s, l, r = v
    if (q, s) not in U: cl.append([-imm[v]]); continue
    tt, d, q2 = U[(q, s)]
    if d == 0:
        u = (q2, tt, l, r)
        cl.append([dead[v], -dead[u]]); cl.append([-imm[v], imm[u]]); link([dead[v]], v, u, 0)
        continue
    A, B = ('L', 'R') if d > 0 else ('R', 'L')          # A gains the cell tt, B loses its nearest cell
    la, lb = (l, r) if d > 0 else (r, l)
    for m in range(N[B]):
        for s1 in (0, 1):
            cl.append([dead[v], -t[B][m][s1][lb]] + [ch[(v, m, s1, l2)] for l2 in range(N[A])])
            for l2 in range(N[A]):
                c = ch[(v, m, s1, l2)]
                u = (q2, s1, l2, m) if d > 0 else (q2, s1, m, l2)
                cl.append([-c, t[A][la][tt][l2]]); cl.append([-c, -dead[u]]); cl.append([-c, -imm[v], imm[u]])
                for a in range(W + 1):
                    for b in range(W + 1):
                        link([-c, -w[A][la][tt][l2][a], -w[B][m][s1][lb][b]], v, u, a - b)
# ---- guide: transitions follow the DFAs; imm is exactly "cannot reach a node without a rule"
for X in 'LR':
    for m in range(N[X]):
        for s in (0, 1):
            for l in range(N[X]):
                if l // KX != DF[X][m // KX][s]: cl.append([-t[X][m][s][l]])
for v in nodes:
    q, s, l, r = v
    cl.append([-imm[v]] if (q, s, l // KX, r // KX) in CAN else [imm[v], dead[v]])
with open(sys.argv[6], 'w') as f:
    f.write('p cnf %d %d\n' % (nv, len(cl)))
    f.write('\n'.join(' '.join(map(str, c)) + ' 0' for c in cl) + '\n')
