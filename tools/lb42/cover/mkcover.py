"""mkcover.py -- plan and write the Lean files that cover a subtree of the (4,2) enumeration (experiment; the Lean
check is layer 1, this script is only a generator).

  mkcover.py OUTDIR MODPREFIX T ROOT [options] CERT1.txt [CERT2.txt ...]

options (before the certificate files):
  --drop CODE,CODE,...   treat these codes as having no certificate (they go to the exception list)
  --only-plan            print the plan and stop
  --ns NAME              Lean namespace of the generated declarations (default URTM.Cover)
  --leaves FILE          the kept codes below ROOT, one per line in increasing order (enum42 list K); leaf counts
                         are then read from this list instead of being recomputed
  --file-leaves F        put consecutive pieces into one file F<k>.lean until it holds F leaves (default: one
                         file P<i>.lean per piece)
  --table FILE           lines "CODE PATH [m|-] [PERM]": try the certificate file PATH first for this code ("m": with
                         the left and the right automaton exchanged; PERM = 4 digits: the state q of the file is the
                         state PERM[q] of this code); the files are loaded when first needed
  --table-base DIR       the PATHs of the table are relative to DIR
  --max-cells N          a table certificate with nL * nR * kL * kR > N is not packed into a piece: the code goes to
                         the exception list (N = 0: no limit)
  --cell-unit U          with --leaves and --table: a leaf weighs max(1, cells of its table certificate // U), and
                         T and F bound the weight of a piece and of a file instead of the number of leaves
  --piece-cells N        once the table certificates packed into one piece hold N cells, further table
                         certificates with more than 16 cells go to the exception list (a piece of a 3-row
                         prefix cannot be split)

ROOT    the prefix: comma separated fields, an even number of them ("6,3" = first row (6,3); "-" = everything)
T       a piece holds at most T leaves when it can be split (a prefix of 3 rows is never split)
--drop  treat these codes as having no certificate (they go to the exception list)

The tree below ROOT is cut as in URTMMeta/Enum42.lean:
  node (p, m) with at most T leaves        -> one piece   Cov  (DecE exc_i) m p            (cov{m}_of_chk{m})
  otherwise: consecutive values a of the next field are grouped into ranges with at most T leaves
                                           -> one piece   CovR (DecE exc_i) m p lo hi      (covR{m}_of_lvl)
             a single value a with more than T leaves is split by the second field b      (covR_of_cov)
                                           -> nodes (p ++ [a, b], m + 1)
Every piece has its own exception list exc_i (the leaves without a certificate).  Join.lean lifts the pieces to
the union excAll (decE_mono) and joins them (covR_join, cov_of_covR) into   Cov (DecE excAll) m ROOT.
"""
import bisect
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mkpiece as M  # noqa: E402

G = M.G


def mirror(c, flip=True, perm=(0, 1, 2, 3)):
    """the certificate data for an image of the machine: the two sides exchanged if flip (left-right mirror), and
    the state q renamed to perm[q] (only the list R of start nodes mentions states)"""
    out = {}
    for k, v in c.items():
        if k == 'R':
            out[k] = sorted((perm[q], s, b, a) if flip else (perm[q], s, a, b) for (q, s, a, b) in v)
        elif flip:
            out[k[:-1] + {'L': 'R', 'R': 'L'}[k[-1]]] = v
        else:
            out[k] = v
    return out


PO = [[M.pair_ok(a, b) for b in range(25)] for a in range(25)]
SIG = [M.sigE(e) for e in range(25)]


class Gen:
    def __init__(self, outdir, modprefix, T, certs, drop, ns='URTM.Cover', leaves=None, file_leaves=0, table=None,
                 max_cells=0, cell_unit=0, piece_cells=0):
        self.max_cells, self.cell_unit, self.piece_cells = max_cells, cell_unit, piece_cells
        self.cells_memo = {}
        self.wsum = None
        self.cur_cells = 0    # cells of the table certificates packed into the piece that is being written
        self.outdir, self.mod, self.T, self.certs, self.drop = outdir, modprefix, T, certs, drop
        self.ns, self.leaves, self.file_leaves, self.table = ns, leaves, file_leaves, table or {}
        self.loaded = {}
        self.memo = {}
        self.pieces = []      # (id, kind, m, p, lo, n, leaves)
        self.join = []        # lines of Join.lean
        self.nj = 0
        self.stats = {}
        self.exc_all = []
        if self.leaves is not None and self.cell_unit:
            # weights: a leaf counts as max(1, cells of its table certificate // cell_unit); T and the file size are
            # then bounds on the weight, which bounds the memory of the kernel check of one piece
            self.wsum = [0]
            for c in self.leaves:
                self.wsum.append(self.wsum[-1] + self.weight(c))

    def cells_of(self, code):
        """nL * nR * kL * kR of the table certificate of the code; 0 if there is none or the file is not readable"""
        first = self.table.get(code)
        if first is None:
            return 0
        path = first[0]
        if path not in self.cells_memo:
            c0 = G.load(path)
            self.cells_memo[path] = 0 if c0 is None else c0['nL'] * c0['nR'] * c0['kL'] * c0['kR']
        return self.cells_memo[path]

    def weight(self, code):
        n = self.cells_of(code)
        if self.max_cells and n > self.max_cells:
            return 1          # an exception: nothing is packed
        return max(1, n // self.cell_unit)

    def kept(self, p):
        """the pairs (a, b) with okA p a and okB p a b (the same set as M.ok_row, computed with tables)"""
        ok = [a for a in range(25) if all(PO[x][a] for x in p)]
        s0 = SIG[p[-2]] * 7 + SIG[p[-1]] if len(p) >= 2 else -1
        return [(a, b) for a in ok for b in ok if PO[a][b] and s0 <= SIG[a] * 7 + SIG[b]]

    def count(self, p):
        if self.leaves is not None:
            sh = 5 * (8 - len(p))
            lo = M.code_of(p + [0] * (8 - len(p)))
            i, j = bisect.bisect_left(self.leaves, lo), bisect.bisect_left(self.leaves, lo + (1 << sh))
            return j - i if self.wsum is None else self.wsum[j] - self.wsum[i]
        key = tuple(p)
        if key not in self.memo:
            self.memo[key] = 1 if len(p) == 8 else sum(self.count(p + [a, b]) for a, b in self.kept(p))
        return self.memo[key]

    # ---- data of one piece -------------------------------------------------------------------------------------
    def leaf(self, p, exc):
        C = None
        code = M.code_of(p)
        if code not in self.drop:
            first = self.table.get(code)
            if first is not None:
                if first not in self.loaded:
                    c0 = G.load(first[0])
                    self.loaded[first] = None if c0 is None else mirror(c0, first[1], first[2])
                c1 = self.loaded[first]
                n1 = 0 if c1 is None else c1['nL'] * c1['nR'] * c1['kL'] * c1['kR']
                if c1 is not None and self.max_cells and n1 > self.max_cells:
                    # too large to be checked inside a piece: an exception (its own theorem, mktexc.py)
                    self.stats['big'] = self.stats.get('big', 0) + 1
                    exc.append(list(p))
                    return 'none'
                if c1 is not None and self.piece_cells and n1 > 16 and self.cur_cells + n1 > self.piece_cells:
                    # the piece cannot be split further and is already full: an exception as well
                    self.stats['overflow'] = self.stats.get('overflow', 0) + 1
                    exc.append(list(p))
                    return 'none'
                if c1 is not None:
                    C = M.find_cert(p, [('table', c1)], self.stats)
                    if C is not None:
                        self.cur_cells += n1
            if C is None:
                C = M.find_cert(p, self.certs, self.stats)
        if C is None:
            exc.append(list(p))
            return 'none'
        return 'some ' + M.pcert(C)

    def entries(self, p, lo, n, exc):
        out = []
        for a, b in self.kept(p):
            if not lo <= a < lo + n:
                continue
            p2 = p + [a, b]
            x = self.leaf(p2, exc) if len(p2) == 8 else '[' + ',\n  '.join(self.entries(p2, 0, 25, exc)) + ']'
            out.append('(%d, %s)' % (a * 25 + b, x))
        return out

    def piece_text(self, pc):
        """the declarations of one piece (exc, data, cov) and its exception list"""
        i, kind, m, p, lo, n, _ = pc
        exc = []
        self.cur_cells = 0
        data = self.entries(p, lo, n, exc)
        self.stats['max piece cells'] = max(self.stats.get('max piece cells', 0), self.cur_cells)
        ty = 'Option PCert'
        for _k in range(4 - m):
            ty = 'List (Nat × %s)' % ty
        name = 'P%d' % i
        if kind == 'cov':
            stmt = 'Cov (DecE %s.exc) %d %s' % (name, m, p)
            prf = 'cov%d_of_chk%d _ _ %s.data (by decide +kernel)' % (m, m, name)
        else:
            stmt = 'CovR (DecE %s.exc) %d %s %d %d' % (name, m, p, lo, lo + n)
            prf = 'covR%d_of_lvl _ _ %d %d %s.data (by decide +kernel)' % (m, lo, n, name)
        src = ['def %s.exc : List (List Nat) := %s' % (name, exc), '',
               'def %s.data : %s := [' % (name, ty), '  ' + ',\n  '.join(data) + ']', '',
               'theorem %s.cov : %s :=' % (name, stmt), '  ' + prf, '']
        return src, exc

    def files(self):
        """the pieces grouped into files: a list of (file name, [pieces])"""
        if not self.file_leaves:
            return [('P%d' % pc[0], [pc]) for pc in self.pieces]
        out, cur, tot = [], [], 0
        for pc in self.pieces:
            cur.append(pc)
            tot += pc[6]
            if tot >= self.file_leaves:
                out.append(('F%d' % len(out), cur))
                cur, tot = [], 0
        if cur:
            out.append(('F%d' % len(out), cur))
        return out

    def write_file(self, name, pcs):
        src = ['import URTMMeta.Enum42', '', 'namespace %s' % self.ns, 'open URTM URTM.Spec URTM.Ghost URTM.Cover', '',
               'set_option maxHeartbeats 0', 'set_option maxRecDepth 1000000',
               '-- one theorem at a time: checked in parallel, the pieces of one file need several GB together',
               'set_option Elab.async false', '']
        nexc = 0
        for pc in pcs:
            txt, exc = self.piece_text(pc)
            src += txt
            self.exc_all += exc
            nexc += len(exc)
        src += ['end %s' % self.ns, '']
        open(os.path.join(self.outdir, name + '.lean'), 'w').write('\n'.join(src))
        return nexc

    # ---- the plan ----------------------------------------------------------------------------------------------
    def piece(self, kind, m, p, lo, n, leaves):
        i = len(self.pieces)
        self.pieces.append((i, kind, m, list(p), lo, n, leaves))
        name = 'L%d' % i
        if kind == 'cov':
            self.join += ['theorem %s : Cov (DecE excAll) %d %s :=' % (name, m, p),
                          '  cov_mono (Q := DecE P%d.exc) (Q\' := DecE excAll)' % i,
                          '    (fun es => decE_mono (e1 := P%d.exc) (e2 := excAll) (by decide +kernel) es) P%d.cov'
                          % (i, i), '']
        else:
            self.join += ['theorem %s : CovR (DecE excAll) %d %s %d %d :=' % (name, m, p, lo, lo + n),
                          '  covR_mono (Q := DecE P%d.exc) (Q\' := DecE excAll)' % i,
                          '    (fun es => decE_mono (e1 := P%d.exc) (e2 := excAll) (by decide +kernel) es) P%d.cov'
                          % (i, i), '']
        return name

    def plan(self, p, m):
        """returns the name of a theorem  Cov (DecE excAll) m p"""
        c = self.count(p)
        if c <= self.T or m == 3:
            return self.piece('cov', m, p, 0, 25, c)
        ca = [0] * 25
        for a, b in self.kept(p):
            ca[a] += self.count(p + [a, b])
        parts = []           # names of theorems CovR ... lo hi, consecutive
        a = 0
        while a < 25:
            if ca[a] > self.T:
                parts.append(self.split_a(p, m, a))
                a += 1
                continue
            hi, tot = a, 0
            while hi < 25 and ca[hi] <= self.T and tot + ca[hi] <= self.T:
                tot += ca[hi]
                hi += 1
            parts.append(self.piece('rng', m, p, a, hi - a, tot))
            a = hi
        self.nj += 1
        name = 'J%d' % self.nj
        expr = parts[-1]
        for x in reversed(parts[:-1]):
            expr = 'covR_join %s (%s)' % (x, expr)
        self.join += ['theorem %s : Cov (DecE excAll) %d %s :=' % (name, m, p), '  cov_of_covR (%s)' % expr, '']
        return name

    def split_a(self, p, m, a):
        kept = set(b for a2, b in self.kept(p) if a2 == a)
        kids = {b: self.plan(p + [a, b], m + 1) for b in sorted(kept)}
        self.nj += 1
        name = 'J%d' % self.nj
        self.join += ['theorem %s : CovR (DecE excAll) %d %s %d %d :=' % (name, m, p, a, a + 1),
                      '  covR_of_cov (by decide) (fun b hb _ hB => by',
                      '    have hb\' : %s := by omega' % ' ∨ '.join('b = %d' % b for b in range(25)),
                      '    rcases hb\' with %s' % ' | '.join(['rfl'] * 25)]
        for b in range(25):
            self.join.append('    · exact %s' % (kids[b] if b in kept else 'absurd hB (by decide)'))
        self.join[-1] += ')'
        self.join.append('')
        return name


def main(argv):
    outdir, mod, T, root = argv[1], argv[2], int(argv[3]), argv[4]
    rest = argv[5:]
    drop, only_plan, ns, leaves, file_leaves, table = set(), False, 'URTM.Cover', None, 0, {}
    table_file, table_base, max_cells, cell_unit, piece_cells = None, '', 0, 0, 0
    while rest and rest[0].startswith('--'):
        if rest[0] == '--drop':
            drop = set(int(x) for x in rest[1].split(','))
            rest = rest[2:]
        elif rest[0] == '--only-plan':
            only_plan = True
            rest = rest[1:]
        elif rest[0] == '--ns':
            ns = rest[1]
            rest = rest[2:]
        elif rest[0] == '--leaves':
            leaves = [int(x) for x in open(rest[1]).read().split()]
            assert all(leaves[i] < leaves[i + 1] for i in range(len(leaves) - 1))
            rest = rest[2:]
        elif rest[0] == '--file-leaves':
            file_leaves = int(rest[1])
            rest = rest[2:]
        elif rest[0] == '--table':
            table_file = rest[1]
            rest = rest[2:]
        elif rest[0] == '--table-base':
            table_base = rest[1]
            rest = rest[2:]
        elif rest[0] == '--max-cells':
            max_cells = int(rest[1])
            rest = rest[2:]
        elif rest[0] == '--cell-unit':
            cell_unit = int(rest[1])
            rest = rest[2:]
        elif rest[0] == '--piece-cells':
            piece_cells = int(rest[1])
            rest = rest[2:]
        else:
            raise SystemExit('unknown option ' + rest[0])
    certs = [(f.split('/')[-1], G.load(f)) for f in rest]
    p = [] if root == '-' else [int(x) for x in root.split(',')]
    if table_file:
        lo = M.code_of(p + [0] * (8 - len(p)))
        hi = lo + (1 << (5 * (8 - len(p))))
        for line in open(table_file):
            x = line.split()
            if len(x) >= 2 and lo <= int(x[0]) < hi:
                table[int(x[0])] = (os.path.join(table_base, x[1]), len(x) >= 3 and x[2] == 'm',
                                    tuple(int(ch) for ch in x[3]) if len(x) >= 4 else (0, 1, 2, 3))
    assert len(p) % 2 == 0 and len(p) <= 6
    os.makedirs(outdir, exist_ok=True)
    g = Gen(outdir, mod, T, certs, drop, ns, leaves, file_leaves, table, max_cells, cell_unit, piece_cells)
    top = g.plan(p, len(p) // 2)
    print('root', p, 'leaves', g.count(p), 'pieces', len(g.pieces), 'joins', g.nj, 'largest piece',
          max(x[6] for x in g.pieces))
    if only_plan or len(g.pieces) <= 200:
        for pc in g.pieces:
            print('  P%d %s m=%d p=%s range=[%d,%d) leaves=%d'
                  % (pc[0], pc[1], pc[2], pc[3], pc[4], pc[4] + pc[5], pc[6]))
    if only_plan:
        return 0
    files = g.files()
    nexc = sum(g.write_file(name, pcs) for name, pcs in files)
    src = ['import %s.%s' % (mod, name) for name, _ in files]
    src += ['', 'namespace %s' % ns, 'open URTM URTM.Spec URTM.Ghost URTM.Cover', '', 'set_option maxHeartbeats 0',
            'set_option maxRecDepth 100000', '',
            'def excAll : List (List Nat) := %s' % sorted(g.exc_all), ''] + g.join
    src += ['theorem cover : Cov (DecE excAll) %d %s := %s' % (len(p) // 2, p, top), '', 'end %s' % ns, '',
            '#print axioms %s.cover' % ns, '']
    open(os.path.join(outdir, 'Join.lean'), 'w').write('\n'.join(src))
    open(os.path.join(outdir, 'exc.txt'), 'w').write(''.join('%d\n' % M.code_of(x) for x in sorted(g.exc_all)))
    print('files', len(files), 'certificates', g.stats, 'exceptions', nexc, [M.code_of(x) for x in g.exc_all[:10]])
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
