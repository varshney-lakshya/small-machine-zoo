"""mkpiece.py -- write a Lean file that checks one piece of the (4,2) cover (experiment; the Lean check is layer 1).

  mkpiece.py MODULE K OUT.lean CERT1.txt [CERT2.txt ...]

Piece = all Good codes whose first row is K (field0 * 25 + field1), enumerated as in URTMMeta/Enum42.lean
(okA, okB = row signatures nondecreasing, nonzero fields pairwise compatible with reversibility).  For each leaf the
first certificate file (T33 / w2 / w3 format, see tools/lb42/ghost_cert.py) whose completion is valid is packed
into a PCert.  Prints the number of leaves per certificate file and the leaves without a certificate.
"""
# ruff: noqa: E741
import os
import sys
sys.set_int_max_str_digits(0)   # packed tables of large certificates have > 4300 digits
sys.path.insert(0, os.environ.get('LB42TOOLS', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')))
import ghost_cert as G  # noqa: E402


def sigE(e):
    return 1 + (e - 1) % 6 if e else 0


def pair_ok(a, b):
    if a == 0 or b == 0 or (a - 1) // 6 != (b - 1) // 6:
        return True
    return (a - 1) % 3 == (b - 1) % 3 and (a - 1) % 6 // 3 != (b - 1) % 6 // 3


def ok_row(p, a, b):
    """okA p a and okB p a b of Enum42.lean"""
    if not all(pair_ok(x, a) for x in p):
        return False
    if len(p) >= 2 and sigE(p[-2]) * 7 + sigE(p[-1]) > sigE(a) * 7 + sigE(b):
        return False
    return pair_ok(a, b) and all(pair_ok(x, b) for x in p)


def code_of(p):
    c = 0
    for i, e in enumerate(p):
        c |= e << (5 * (7 - i))
    return c


def pack(vals, b):
    x = 0
    for i, v in enumerate(vals):
        assert 0 <= v < (1 << b)
        x |= v << (b * i)
    return x


def pcert(C):
    nL, nR, kL, kR = C['nL'], C['nR'], C['kL'], C['kR']
    tab = [C['tab'][q][s][l][r][a][bb] for q in range(4) for s in range(2) for l in range(nL) for r in range(nR)
           for a in range(kL) for bb in range(kR)]
    flat = {nm: [y for x in C[nm] for y in x] for nm in ('dL', 'dR', 'pL', 'iL', 'pR', 'iR')}
    for nm in ('vL', 'vR'):
        flat[nm] = [y for row in C[nm] for x in row for y in x]
    flat['st'] = [y for row in C['st'] for x in row for y in x]
    flat['tab'] = tab
    mx = max(max(v) if v else 0 for v in flat.values())
    b = max(1, mx.bit_length())
    f = {nm: pack(v, b) for nm, v in flat.items()}
    return ('{ b := %d, qn := 4, nL := %d, nR := %d, kL := %d, kR := %d, wm := %d, gm := %d, ' % (
        b, nL, nR, kL, kR, C['wm'], C['gm']) + ', '.join('%s := %d' % (k, f[k]) for k in
        ('dL', 'dR', 'pL', 'iL', 'pR', 'iR', 'vL', 'vR', 'st', 'tab')) + ' }')


def find_cert(p, certs, stats):
    U = G.decode(code_of(p))
    for name, c0 in certs:
        C = G.complete(U, c0)
        if C is not None and G.valid(U, C):
            stats[name] = stats.get(name, 0) + 1
            return C
    return None


def build(p, certs, stats, missing):
    """data for the levels below the prefix p (a list of rows already kept)"""
    out = []
    for k in range(625):
        p2 = p + [k // 25, k % 25]
        if not ok_row(p, k // 25, k % 25):
            continue
        if len(p2) == 8:
            C = find_cert(p2, certs, stats)
            if C is None:
                missing.append(p2)
                out.append('(%d, none)' % k)
                continue
            out.append('(%d, some %s)' % (k, pcert(C)))
        else:
            out.append('(%d, [%s])' % (k, ',\n  '.join(build(p2, certs, stats, missing))))
    return out


def main(argv):
    mod, K, outp = argv[1], int(argv[2]), argv[3]
    certs = [(f.split('/')[-1], G.load(f)) for f in argv[4:]]
    p = [K // 25, K % 25]
    stats, missing = {}, []
    data = build(p, certs, stats, missing)
    src = ['import URTMMeta.Enum42', '', 'namespace URTM.Cover', 'open URTM URTM.Spec URTM.Ghost', '',
           'set_option maxHeartbeats 0', 'set_option maxRecDepth 1000000', '',
           'def %s.exc : List (List Nat) := %s' % (mod, str(missing)), '',
           'def %s.data : List (Nat × List (Nat × List (Nat × Option PCert))) := [' % mod,
           '  ' + ',\n  '.join(data) + ']', '',
           'theorem %s.cov : Cov (DecE %s.exc) 1 [%d, %d] :=' % (mod, mod, p[0], p[1]),
           '  cov1_of_chk1 _ _ %s.data (by decide +kernel)' % mod, '', 'end URTM.Cover', '',
           '#print axioms URTM.Cover.%s.cov' % mod, '']
    open(outp, 'w').write('\n'.join(src))
    print('piece', K, 'leaves', sum(stats.values()) + len(missing), 'by', stats, 'missing', len(missing),
          [code_of(x) for x in missing[:10]])
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
