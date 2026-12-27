"""mktable.py -- the table "leaf code -> certificate file" for mkcover.py --table (experiment, layer 3; the Lean
check of the generated pieces is what counts).

  mktable.py OUT.txt UNRESOLVED.txt BASE FAMDIR LEAFDIR CERTDIR [CERTDIR ...]

BASE      the certificate paths in OUT.txt are written relative to this directory (mkcover.py --table-base)

LEAFDIR   *part_*/by_<family>.txt (the leaves closed by a family, from leaf/job/run_leaf.sh) and part_*/rem.txt (the
          leaves that no family closes)
FAMDIR    the family files d_<family>.txt
CERTDIR   certificate files named [prefix_]<code>.txt for single machines.  A leaf of rem.txt is matched to a file
          through the 48 images of its machine (24 renamings of the states, with and without the left-right
          mirror); the file is accepted only if ghost_cert.complete and ghost_cert.valid succeed on the leaf's own
          table (with the two sides exchanged when the match used the mirror, otherwise as it is; both are tried; the states in
          the start list of the file are renamed back to those of the leaf).
"""
import glob
import itertools
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mkcover as K  # noqa: E402

G = K.G


def images(code):
    """the codes of the 48 images of the machine: (code, mirrored?, pi) with state q of the machine = state pi[q]
    of the image"""
    U = G.decode(code)
    out = []
    for pi in itertools.permutations(range(4)):
        for mir in (False, True):
            c = 0
            for (q, s, w, d, q2) in U:
                e = pi[q2] * 6 + w * 3 + ((-d if mir else d) + 1) + 1
                c |= e << (5 * (7 - (pi[q] * 2 + s)))
            out.append((c, mir, pi))
    return out


def main(argv):
    out, unres, base, famdir, leafdir = argv[1:6]
    rel = lambda path: os.path.relpath(path, base)   # noqa: E731
    files = {}
    for d in argv[6:]:
        for f in sorted(glob.glob(os.path.join(d, '*.txt'))):
            m = re.search(r'(\d+)\.txt$', f)
            if m:
                files.setdefault(int(m.group(1)), []).append(os.path.abspath(f))
    lines, n_fam, n_one, bad = [], {}, 0, []
    for f in sorted(glob.glob(os.path.join(leafdir, '*part_*', 'by_*.txt'))):
        fam = os.path.basename(f)[3:-4]
        path = os.path.abspath(os.path.join(famdir, 'd_%s.txt' % fam))
        assert os.path.exists(path), path
        for x in open(f).read().split():
            lines.append('%s %s' % (x, rel(path)))
            n_fam[fam] = n_fam.get(fam, 0) + 1
    cache = {}
    for f in sorted(glob.glob(os.path.join(leafdir, '*part_*', 'rem.txt'))):
        for x in open(f).read().split():
            code = int(x)
            U = G.decode(code)
            hit = None
            for c, mir, pi in images(code):
                inv = tuple(pi.index(q) for q in range(4))      # state q of the file = state inv[q] of the leaf
                for path in files.get(c, []):
                    for flip in (mir, not mir):
                        key = (path, flip, inv)
                        if key not in cache:
                            c0 = G.load(path)
                            cache[key] = None if c0 is None else K.mirror(c0, flip, inv)
                        c0 = cache[key]
                        if c0 is None:
                            continue
                        C = G.complete(U, c0)
                        if C is not None and G.valid(U, C):
                            hit = key
                            break
                    if hit:
                        break
                if hit:
                    break
            if hit:
                lines.append('%d %s %s %s' % (code, rel(hit[0]), 'm' if hit[1] else '-', ''.join(map(str, hit[2]))))
                n_one += 1
            else:
                bad.append(code)
    open(out, 'w').write('\n'.join(lines) + '\n')
    open(unres, 'w').write(''.join('%d\n' % c for c in sorted(bad)))
    print('by family', sum(n_fam.values()), n_fam)
    print('by a single-machine certificate', n_one, 'unresolved', len(bad))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
