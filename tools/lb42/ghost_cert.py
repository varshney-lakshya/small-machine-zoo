#!/usr/bin/env python3
"""ghost_cert.py -- certificates for URTMMeta/Ghost.lean (T34): weights that also depend on a near-to-far
automaton, tracked as two ghost states.  The automaton need not be a permutation automaton: when the head leaves a
cell with the symbol t, the ghost a of that side becomes a chosen I_t(a).  `valid` (as GCert.Valid) asks for
P_t(I_t(a)) = a only on an edge from a live node to a node that is not imm; `complete` is stricter and refuses a
certificate with a push from a node of R whose chosen ghost is not a preimage.

A certificate file is either

  * the T33 format (see weighted_cert.py): nL, then nL lines "d0 d1 [w0 w1]", then the same for the right side.
    It is read as a ghost certificate with one ghost state on each side.
  * the ghost format: the word "w2", then for the left and for the right side
        n k                      far states, ghost states
        n lines   "d0 d1"        far automaton (far end -> head); state 0 = all blank
        2 lines   k numbers      the permutations P_0 and P_1 of the ghost automaton (head -> far end)
        n lines   2k numbers     weights: for each ghost state a, the pair w(fl, a, 0) w(fl, a, 1)
    and then m and m lines "q s a b": the set R of (state, head symbol, left ghost, right ghost) the run may use.
    R has to contain some (q, s, a, b) for every (q, s) and has to be closed under the moves.
  * the format "w3": as "w2", but P_0, P_1 are arbitrary maps and two more lines of k numbers follow them, the
    choices I_0 and I_1.  Every push from a node of R has to satisfy P_t(I_t(a)) = a.

`complete` fills in the node table (dead = outside R, imm = cannot reach a node without a rule, g = the least
non-negative potential for the given automata, weights, R and imm).  It expects what `wellformed` accepts.
`valid` mirrors `GCert.Valid 1 U C` of Ghost.lean (including the defaults of `List.getD`) for machines given as
tuples of natural numbers with a direction in {-1, 0, 1} and certificates whose entries are natural numbers; it does
not check these types itself.  A certificate accepted here is expected to pass `decide +kernel`; the Lean kernel is
the judge, this is the pre-check.

usage: ghost_cert.py lean NAME CODE CERTFILE     Lean definitions NAME.U, NAME.C and the theorem
       ghost_cert.py one CODE CERTFILE           OK / NONE / MALFORMED and the sizes
       ghost_cert.py check CERTDIR codes.txt     check CERTDIR/<code>.txt for every code; exit 1 unless all OK
Scope: a tool for single machines.  It does not claim anything about machines it was not run on.
"""
import sys

DIRS = {-1: 'L', 0: 'Z', 1: 'R'}


def decode(code):
    """census code -> list of quintuples (p, s, t, d, q); None if the code is out of range."""
    if not (isinstance(code, int) and 0 <= code < 1 << 40):
        return None
    U = []
    for i in range(8):
        c = (code >> (5 * (7 - i))) & 31
        if c > 24:
            return None
        if c:
            c -= 1
            U.append((i >> 1, i & 1, (c % 6) // 3, c % 3 - 1, c // 6))
    return U


def load(path):
    """-> dict with nL nR kL kR dL dR pL pR iL iR vL vR R, or None if the layout is not one of the formats.
    Checked here: the sizes n, k, m and, for w2, that P_0, P_1 are permutations.  The ranges of the table entries
    are checked by `wellformed`.  The formats w2 and w3 are read as whitespace-separated numbers: line breaks are
    not significant for them (only the T33 format is read line by line)."""
    try:
        T = open(path).read().split()
        ghost = bool(T) and T[0] in ('w2', 'w3')
        chosen = bool(T) and T[0] == 'w3'
        pos = [1 if ghost else 0]

        def rd():
            x = int(T[pos[0]])
            pos[0] += 1
            return x
        c = {}
        cols = 0
        if not ghost:
            # T33: the layout is read line by line.  A line with one number starts an automaton, the lines after it
            # are its states; every state line of both automata has the same number of columns (2 or 4).
            lines = [ln.split() for ln in open(path).read().split('\n') if ln.split()]
            if len(lines) < 2 or len(lines[0]) != 1:
                return None
            n0 = int(lines[0][0])
            if n0 < 1 or len(lines) < n0 + 2 or len(lines[n0 + 1]) != 1:
                return None
            n1 = int(lines[n0 + 1][0])
            body = lines[1:n0 + 1] + lines[n0 + 2:]
            if n1 < 1 or len(lines) != n0 + n1 + 2 or len(body[0]) not in (2, 4):
                return None
            cols = len(body[0])
            if any(len(ln) != cols for ln in body):
                return None
        for sd in 'LR':
            n = rd()
            k = rd() if ghost else 1
            if n < 1 or k < 1 or n > 10000 or k > 64:
                return None
            if ghost:
                d = [(rd(), rd()) for _ in range(n)]
                P = [[rd() for _ in range(k)] for _ in range(2)]
                if chosen:
                    c['i' + sd] = [[rd() for _ in range(k)] for _ in range(2)]
                elif any(sorted(pi) != list(range(k)) for pi in P):
                    return None
                else:
                    c['i' + sd] = [[pi.index(x) for x in range(k)] for pi in P]
                v = [[(0, 0)] * k for _ in range(n)]
                for fl in range(n):
                    for a in range(k):
                        v[fl][a] = (rd(), rd())
            else:
                d = []
                v = []
                P = [[0], [0]]
                c['i' + sd] = [[0], [0]]
                for fl in range(n):
                    d.append((rd(), rd()))
                    v.append([(rd(), rd()) if cols == 4 else ((0 if fl == 0 else 1), 1)])
            c['n' + sd], c['k' + sd], c['d' + sd], c['p' + sd], c['v' + sd] = n, k, d, P, v
        if ghost:
            m = rd()
            if m < 0:
                return None
            c['R'] = sorted({(rd(), rd(), rd(), rd()) for _ in range(m)})
            if pos[0] != len(T):
                return None
        else:
            c['R'] = [(q, s, 0, 0) for q in range(4) for s in (0, 1)]
        return c
    except (IndexError, ValueError, OSError):
        return None


def wellformed(c):
    """shape and ranges of what `load` returned (so that `complete` cannot index out of range)."""
    try:
        for sd in 'LR':
            n, k, d, P, v = c['n' + sd], c['k' + sd], c['d' + sd], c['p' + sd], c['v' + sd]
            if len(d) != n or len(v) != n or len(P) != 2:
                return False
            if any(len(x) != 2 or not all(isinstance(y, int) and 0 <= y < n for y in x) for x in d):
                return False
            Iv = c['i' + sd]
            if len(Iv) != 2 or any(len(pi) != k or not all(isinstance(y, int) and 0 <= y < k for y in pi)
                                   for pi in list(P) + list(Iv)):
                return False
            if any(len(row) != k or any(len(x) != 2 or not all(isinstance(y, int) and y >= 0 for y in x)
                                        for x in row) for row in v):
                return False
        for x in c['R']:
            if len(x) != 4 or not (0 <= x[0] < 4 and x[1] in (0, 1) and 0 <= x[2] < c['kL'] and 0 <= x[3] < c['kR']):
                return False
        return True
    except (KeyError, TypeError):
        return False


def complete(U, c):
    """-> full certificate (dict with the fields of GCert), or None (R not closed / not covering, a push without the
    chosen preimage, a positive cycle among the nodes that can halt, two different rules for one (state, symbol)).
    Precondition: `wellformed(c)`; U as returned by `decode`."""
    rule = {}
    for p, s, t, d, q in U:
        if rule.setdefault((p, s), (t, d, q)) != (t, d, q):
            return None
    nL, nR, kL, kR = c['nL'], c['nR'], c['kL'], c['kR']
    dL, dR, PL, PR, vL, vR = c['dL'], c['dR'], c['pL'], c['pR'], c['vL'], c['vR']
    IL, IR = c['iL'], c['iR']
    R = set(c['R'])
    start = {}
    for x in sorted(R):
        start.setdefault((x[0], x[1]), (x[2], x[3]))
    if len(start) != 8:
        return None

    def edges(v):
        q, s, fl, r, a, b = v                    # fl, r: summaries of the whole halves
        t, d, q2 = rule[(q, s)]
        if d == 0:
            return [((q2, t, fl, r, a, b), 0)]
        out = []
        if d > 0:
            a2 = IL[t][a]
            if PL[t][a2] != a:
                return None
            for r1 in range(nR):
                for s1 in (0, 1):
                    if dR[r1][s1] == r:
                        out.append(((q2, s1, dL[fl][t], r1, a2, PR[s1][b]), vL[fl][a2][t] - vR[r1][b][s1]))
        else:
            b2 = IR[t][b]
            if PR[t][b2] != b:
                return None
            for l1 in range(nL):
                for s1 in (0, 1):
                    if dL[l1][s1] == fl:
                        out.append(((q2, s1, l1, dR[r][t], PL[s1][a], b2), vR[r][b2][t] - vL[l1][a][s1]))
        return out
    nodes = [(q, s, fl, r, a, b) for (q, s, a, b) in sorted(R) for fl in range(nL) for r in range(nR)]
    E = {}
    for v in nodes:
        if (v[0], v[1]) not in rule:
            E[v] = None
            continue
        E[v] = edges(v)
        if E[v] is None:                         # a push without the chosen preimage at a node of R
            return None
        for u, _ in E[v]:
            if (u[0], u[1], u[4], u[5]) not in R:
                return None
    rev = {}
    for v in nodes:
        for u, _ in E[v] or ():
            rev.setdefault(u, []).append(v)
    can = {v for v in nodes if E[v] is None}
    stack = list(can)
    while stack:
        u = stack.pop()
        for v in rev.get(u, ()):
            if v not in can:
                can.add(v)
                stack.append(v)
    g = {v: 0 for v in can}
    order = sorted(can)
    for _ in range(len(order) + 2):
        changed = False
        for v in order:
            for u, dlt in E[v] or ():
                if u in can and g[u] + dlt > g[v]:
                    g[v] = g[u] + dlt
                    changed = True
        if not changed:
            break
    else:
        return None
    tab = [[[[[[2] * kR for _ in range(kL)] for _ in range(nR)] for _ in range(nL)] for _ in range(2)]
           for _ in range(4)]
    for v in nodes:
        q, s, fl, r, a, b = v
        tab[q][s][fl][r][a][b] = 3 + g[v] if v in can else 1
    return dict(nL=nL, nR=nR, kL=kL, kR=kR, dL=[tuple(x) for x in dL], dR=[tuple(x) for x in dR],
                pL=[(PL[0][a], PL[1][a]) for a in range(kL)], iL=[(IL[0][a], IL[1][a]) for a in range(kL)],
                pR=[(PR[0][a], PR[1][a]) for a in range(kR)], iR=[(IR[0][a], IR[1][a]) for a in range(kR)],
                vL=[[tuple(x) for x in row] for row in vL], vR=[[tuple(x) for x in row] for row in vR],
                wm=max([y for row in vL + vR for x in row for y in x] + [0]), gm=max(list(g.values()) + [0]),
                st=[[start[(q, s)] for s in (0, 1)] for q in range(4)], tab=tab)


# ---- the mirror of GCert.Valid (sigma = 1) ------------------------------------------------------------------

def getD(xs, i, d):
    return xs[i] if 0 <= i < len(xs) else d


def pr(xs, i, a):
    return getD(xs, i, (0, 0))[0 if a == 0 else 1]


def bit(x):
    return 0 if x == 0 else 1


def valid(U, C):
    def dl(fl, s): return pr(C['dL'], fl, s)
    def dr(fl, s): return pr(C['dR'], fl, s)
    def PLf(s, a): return pr(C['pL'], a, s)
    def ILf(s, a): return pr(C['iL'], a, s)
    def PRf(s, a): return pr(C['pR'], a, s)
    def IRf(s, a): return pr(C['iR'], a, s)
    def wl(fl, a, s): return pr(getD(C['vL'], fl, []), a, s)
    def wr(fl, a, s): return pr(getD(C['vR'], fl, []), a, s)
    def ent(q, s, fl, r, a, b):
        return getD(getD(getD(getD(getD(getD(C['tab'], q, []), s, []), fl, []), r, []), a, []), b, 0)
    def dead(*v): return ent(*v) == 2
    def imm(*v): return ent(*v) == 1
    def g(*v): return min(max(ent(*v) - 3, 0), C['gm'])
    def sa(q, s): return getD(getD(C['st'], q, []), s, (0, 0))[0]
    def sb(q, s): return getD(getD(C['st'], q, []), s, (0, 0))[1]
    nL, nR, kL, kR, wm = C['nL'], C['nR'], C['kL'], C['kR'], C['wm']
    # Deterministic and the symbols
    seen = {}
    for p, s, t, d, q in U:                      # Deterministic: same (p, s) -> the same rule (repeats are allowed)
        if seen.setdefault((p, s), (s, t, d, q)) != (s, t, d, q):
            return False
    if any(s not in (0, 1) or t not in (0, 1) for p, s, t, d, q in U):
        return False

    def autok(n, k, dlt, P, Iv, w):
        if not (0 < n and dlt(0, 0) == 0):
            return False
        for fl in range(n):
            for s in (0, 1):
                if not dlt(fl, s) < n:
                    return False
                if (fl != 0 or s != 0) and dlt(fl, s) == 0:
                    return False
        if not 0 < k:
            return False
        for a in range(k):
            for s in (0, 1):
                if not (P(s, a) < k and Iv(s, a) < k):
                    return False
        for fl in range(n):
            for a in range(k):
                for s in (0, 1):
                    x = w(fl, a, s)
                    if not x <= wm:
                        return False
                    if fl == 0 and s == 0 and x != 0:
                        return False
                    if (fl != 0 or s != 0) and not 1 <= x:
                        return False
        return True
    if not autok(nL, kL, dl, PLf, ILf, wl) or not autok(nR, kR, dr, PRf, IRf, wr):
        return False

    def edge(inv, v, u, gain, loss):
        if dead(*v):
            return True
        if dead(*u):
            return False
        if imm(*v) and not imm(*u):
            return False
        return imm(*u) or (inv and g(*u) + gain <= g(*v) + loss)
    for p, s, t, d, q in U:
        bs, bt = bit(s), bit(t)
        for fl in range(nL):
            for rr in range(nR):
                for a in range(kL):
                    for b in range(kR):
                        if d == 0:
                            if not edge(True, (p, bs, fl, rr, a, b), (q, bt, fl, rr, a, b), 0, 0):
                                return False
                        elif d > 0:
                            for s1 in (0, 1):
                                if not edge(PLf(bt, ILf(bt, a)) == a, (p, bs, fl, dr(rr, s1), a, b),
                                            (q, s1, dl(fl, bt), rr, ILf(bt, a), PRf(s1, b)),
                                            wl(fl, ILf(bt, a), bt), wr(rr, b, s1)):
                                    return False
                        else:
                            for s1 in (0, 1):
                                if not edge(PRf(bt, IRf(bt, b)) == b, (p, bs, dl(fl, s1), rr, a, b),
                                            (q, s1, fl, dr(rr, bt), PLf(s1, a), IRf(bt, b)),
                                            wr(rr, IRf(bt, b), bt), wl(fl, a, s1)):
                                    return False
    has = {(p, s) for p, s, t, d, q in U}
    for q in range(len(C['tab'])):
        for s in (0, 1):
            for fl in range(nL):
                for r in range(nR):
                    for a in range(kL):
                        for b in range(kR):
                            if imm(q, s, fl, r, a, b) and (q, s) not in has:
                                return False
    for q in range(len(C['st'])):
        for s in (0, 1):
            if not (sa(q, s) < kL and sb(q, s) < kR):
                return False
    for q in range(len(C['tab'])):
        for s in (0, 1):
            for fl in range(nL):
                for r in range(nR):
                    if dead(q, s, fl, r, sa(q, s), sb(q, s)):
                        return False
    return True


def certify(code, path):
    """-> ('OK', C) | ('MISSING' | 'MALFORMED' | 'NONE', None)"""
    U = decode(code)
    if U is None:
        return 'MALFORMED', None
    try:
        open(path).close()
    except OSError:
        return 'MISSING', None
    c = load(path)
    if c is None or not wellformed(c):
        return 'MALFORMED', None
    C = complete(U, c)
    if C is None or not valid(U, C):
        return 'NONE', None
    return 'OK', C


# ---- Lean output ----------------------------------------------------------------------------------------------

def lean_defs(name, code, C):
    U = decode(code)
    quints = ', '.join('⟨%d, %d, %d, .%s, %d⟩' % (p, s, t, DIRS[d], q) for p, s, t, d, q in U)

    def pairs(xs):
        return '[' + ', '.join('(%d, %d)' % x for x in xs) + ']'

    def nest(x):
        return '[' + ', '.join(nest(y) for y in x) + ']' if isinstance(x, list) else str(x)
    out = ['def %s.U : List Quint :=\n  [%s]' % (name, quints),
           'def %s.C : GCert :=\n  { nL := %d, nR := %d, kL := %d, kR := %d, wm := %d, gm := %d,' %
           (name, C['nL'], C['nR'], C['kL'], C['kR'], C['wm'], C['gm'])]
    for f in ('dL', 'dR', 'pL', 'iL', 'pR', 'iR'):
        out.append('    %s := %s,' % (f, pairs(C[f])))
    for f in ('vL', 'vR', 'st'):
        out.append('    %s := [%s],' % (f, ', '.join(pairs(row) for row in C[f])))
    out.append('    tab := %s }' % nest(C['tab']))
    return '\n'.join(out)


def lean(name, code, C):
    return (lean_defs(name, code, C) + '\n'
            'theorem %s.not_universal : ¬ IsUTMStrict %s.U :=\n'
            '  no_URTMStrict_gcert (σ := 1) (C := %s.C) (by decide +kernel)\n' % (name, name, name))


def main(argv):
    if len(argv) == 5 and argv[1] == 'lean':
        st, C = certify(int(argv[3]), argv[4])
        if st != 'OK':
            print(st, file=sys.stderr)
            return 1
        print(lean(argv[2], int(argv[3]), C))
        return 0
    if len(argv) == 4 and argv[1] == 'one':
        st, C = certify(int(argv[2]), argv[3])
        print(st if C is None else 'OK nL %d nR %d kL %d kR %d wm %d gm %d' %
              (C['nL'], C['nR'], C['kL'], C['kR'], C['wm'], C['gm']))
        return 0 if st == 'OK' else 1
    if len(argv) == 4 and argv[1] == 'check':
        cnt = {}
        for line in open(argv[3]):
            if not line.strip():
                continue
            code = int(line.split()[0])
            st, _ = certify(code, '%s/%d.txt' % (argv[2], code))
            cnt[st] = cnt.get(st, 0) + 1
            if st != 'OK':
                print(code, st)
        print('certificates', ' '.join('%s %d' % kv for kv in sorted(cnt.items())))
        return 0 if set(cnt) <= {'OK'} else 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
