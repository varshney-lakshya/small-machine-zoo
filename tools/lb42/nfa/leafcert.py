"""leafcert.py -- carry an annotated certificate (T35, JSON of sat_n.py / annot_cert.py) of a class representative
over to an image of the machine: a renaming of the states, possibly with the left-right mirror (experiment, layer 3;
the result is checked by annot_cert.valid here and by the Lean kernel later).

  leafcert.py OUTDIR CERTDIR LEAVES.txt     for every code in LEAVES.txt: find a certificate CERTDIR/<code'>.json of
                                            one of its 48 images, transform it, check it, write OUTDIR/<code>.json
  leafcert.py --selftest CERTDIR            every image of every certificate in CERTDIR (blank state 0 only)
"""
# ruff: noqa: E741
import glob
import itertools
import json
import os
import sys

sys.path.insert(0, os.environ.get('LB42TOOLS', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')))
import annot_cert as A  # noqa: E402
from ghost_cert import decode  # noqa: E402


def images(code):
    """(image code, mirrored?, pi): state q of the machine = state pi[q] of the image"""
    U = decode(code)
    out = []
    for pi in itertools.permutations(range(4)):
        for mir in (False, True):
            c = 0
            for (q, s, w, d, q2) in U:
                e = pi[q2] * 6 + w * 3 + ((-d if mir else d) + 1) + 1
                c |= e << (5 * (7 - (pi[q] * 2 + s)))
            out.append((c, mir, pi))
    return out


def transform(J, code, mir, pi):
    """J is a certificate of the image (state pi[q] of the image = state q of `code`); the result is for `code`."""
    inv = [pi.index(q) for q in range(4)]
    a, b = ('R', 'L') if mir else ('L', 'R')
    K = {'code': code, 'nL': J['n' + a], 'nR': J['n' + b], 'tL': J['t' + a], 'tR': J['t' + b],
         'iL': J['i' + a], 'iR': J['i' + b], 'zL': J.get('z' + a, [0]), 'zR': J.get('z' + b, [0])}
    K['nodes'] = [[inv[q], s, (r if mir else l), (l if mir else r), st, g] for q, s, l, r, st, g in J['nodes']]
    return K


def check(K):
    C = A.convert(K)
    return C is not None and A.valid(decode(K['code']), C)


def find(code, certs):
    for c, mir, pi in images(code):
        if c in certs:
            K = transform(certs[c], code, mir, pi)
            if check(K):
                return K
    return None


def load_dir(d):
    certs = {}
    for f in sorted(glob.glob(os.path.join(d, '*.json'))):
        J = json.load(open(f))
        certs[J['code']] = J
    return certs


def main(argv):
    if argv[1] == '--selftest':
        certs = load_dir(argv[2])
        for c0, J in sorted(certs.items()):
            if J.get('zL', [0]) != [0] or J.get('zR', [0]) != [0]:
                print(c0, 'skipped (more than one blank state)')
                continue
            im = images(c0)
            ok = sum(1 for c, mir, pi in im if check(transform(J, c0, False, (0, 1, 2, 3))) and
                     find(c, {c0: J}) is not None)
            print(c0, 'images', len(set(c for c, _, _ in im)), 'ok', ok, 'of', len(im))
        return 0
    outdir, certs = argv[1], load_dir(argv[2])
    os.makedirs(outdir, exist_ok=True)
    n = bad = 0
    for x in open(argv[3]).read().split():
        K = find(int(x), certs)
        if K is None:
            bad += 1
            print('NONE', x)
            continue
        json.dump(K, open(os.path.join(outdir, x + '.json'), 'w'))
        n += 1
    print('written', n, 'none', bad)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
