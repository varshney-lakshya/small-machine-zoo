"""mktop.py -- the top of the (4,2) cover: joins the covers of the first rows into  Cov (DecE excTop) 0 []  and applies
no_URTM42_of_cov0 (generator only; the Lean check is layer 1).

  mktop.py OUT.lean MODPREFIX [--dry] [--exc DIR EXCMOD CLOSED.txt] A,B [A,B ...]

--exc DIR EXCMOD CLOSED.txt   also prove the hypothesis on the exceptions as far as possible: DIR/R<A>_<B>/exc.txt
          lists the exception codes of each first row (written by mkcover.py); a code listed in CLOSED.txt has the
          theorem  URTM.Cover.Exc.d<code> : DecOn 1 (tableOf <fields>)  in the module EXCMOD (mkexc.py); the other
          exception codes form the list `openCodes`, and the final theorem assumes decidability for them only.

Each A,B names a first row whose cover is the theorem  URTM.Cover.R<A>_<B>.cover : Cov (DecE R<A>_<B>.excAll) 1 [A, B]
in the module MODPREFIX.R<A>_<B>.Join.  excTop is the concatenation of their exception lists.
Without --dry every first row kept by the enumeration must be listed.  With --dry the covers of the other kept first
rows are a hypothesis of the theorems (a test of the joining path; nothing is claimed about those rows).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mkpiece as M  # noqa: E402


def main(argv):
    out, mod = argv[1], argv[2]
    rest = argv[3:]
    dry = rest[0] == '--dry'
    if dry:
        rest = rest[1:]
    exc = None
    if rest[0] == '--exc':
        exc = (rest[1], rest[2], set(int(x) for x in open(rest[3]).read().split()))
        rest = rest[4:]
    have = [tuple(int(x) for x in r.split(',')) for r in rest]
    kept = [(a, b) for a in range(25) for b in range(25) if M.ok_row([], a, b)]
    missing = [ab for ab in kept if ab not in have]
    assert all(ab in kept for ab in have) and len(set(have)) == len(have)
    if missing and not dry:
        raise SystemExit('missing first rows: %s' % missing[:20])
    n = len(have)
    src = ['import %s.R%d_%d.Join' % (mod, a, b) for a, b in have]
    if exc:
        src.append('import %s' % exc[1])
    src += ['', 'namespace URTM.Cover.Top', 'open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted URTM.Ghost',
            'open URTM.Cover', '',
            'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000', '',
            'theorem liftL {e1 e2 : List (List Nat)} {m : Nat} {p : List Nat} (H : Cov (DecE e1) m p) :',
            '    Cov (DecE (e1 ++ e2)) m p :=',
            '  cov_mono (fun es => decE_mono (fun e he => List.mem_append_left _ he) es) H', '',
            'theorem liftR {e1 e2 : List (List Nat)} {m : Nat} {p : List Nat} (H : Cov (DecE e2) m p) :',
            '    Cov (DecE (e1 ++ e2)) m p :=',
            '  cov_mono (fun es => decE_mono (fun e he => List.mem_append_right _ he) es) H', '',
            'def exc%d : List (List Nat) := []' % n]
    for k in range(n - 1, -1, -1):
        a, b = have[k]
        src.append('def exc%d : List (List Nat) := R%d_%d.excAll ++ exc%d' % (k, a, b, k + 1))
    src += ['', '/-- the exception list of the whole cover -/', 'abbrev excTop : List (List Nat) := exc0', '']
    # every exception of a first row is in the whole list (no computation: the list is a chain of appends)
    src += ['theorem sub0 : ∀ e ∈ exc0, e ∈ exc0 := fun _ h => h']
    for k in range(n):
        src.append('theorem sub%d : ∀ e ∈ exc%d, e ∈ exc0 := fun e he => sub%d e (List.mem_append_right _ he)'
                   % (k + 1, k + 1, k))
    src.append('')
    for k, (a, b) in enumerate(have):
        src += ['theorem C%d_%d_at0 : Cov (DecE exc0) 1 [%d, %d] :=' % (a, b, a, b),
                '  cov_mono (Q := DecE R%d_%d.excAll) (Q\' := DecE exc0)' % (a, b),
                '    (fun es => decE_mono (e1 := R%d_%d.excAll) (e2 := exc0)' % (a, b),
                '      (fun e he => sub%d e (List.mem_append_left _ he)) es) R%d_%d.cover' % (k, a, b), '']
    hyp = ''
    if missing:
        hyp = (' (hyp : ∀ a b, a < 25 → b < 25 → (a, b) ∉ [%s] → Cov (DecE excTop) 1 [a, b])'
               % ', '.join('(%d, %d)' % ab for ab in have))
    src += ['theorem cover%s : Cov (DecE excTop) 0 [] := by' % hyp]
    for a in range(25):
        src += ['  have A%d : CovR (DecE excTop) 0 [] %d %d :=' % (a, a, a + 1),
                '    covR_of_cov (by decide) (fun b hb _ hB => by',
                '      have hb\' : %s := by omega' % ' ∨ '.join('b = %d' % b for b in range(25)),
                '      rcases hb\' with %s' % ' | '.join(['rfl'] * 25)]
        for b in range(25):
            if (a, b) in have:
                src.append('      · exact C%d_%d_at0' % (a, b))
            elif (a, b) in kept:
                src.append('      · exact hyp %d %d (by decide) (by decide) (by decide)' % (a, b))
            else:
                src.append('      · exact absurd hB (by decide)')
        src[-1] += ')'
    expr = 'A24'
    for a in range(23, -1, -1):
        expr = 'covR_join A%d (%s)' % (a, expr)
    src += ['  exact cov_of_covR (%s)' % expr, '']
    src += ['/-- No universal reversible machine with at most 4 states and 2 symbols, provided halting is decidable for',
            '    the codes in `excTop`%s. -/' % (' and the hypothesis `hyp` on the other first rows holds' if missing else ''),
            'theorem no_URTM42%s' % hyp,
            '    (hexc : ∀ e ∈ excTop, DecOn 1 (tableOf e)) {U : List Quint} (hdet : Spec.Deterministic U)',
            '    (hrev : Spec.Reversible U) (h4 : Spec.NStates U ≤ 4) (h2 : Spec.NSyms U = 2) :',
            '    ¬ Spec.IsUTMStrict U :=',
            '  no_URTM42_of_cov0 %s hexc hdet hrev h4 h2' % ('(cover hyp)' if missing else 'cover'), '',
            '']
    tail = ['#print axioms URTM.Cover.Top.cover', '#print axioms URTM.Cover.Top.no_URTM42']
    if exc:
        fields = lambda c: [(c >> (5 * (7 - i))) & 31 for i in range(8)]   # noqa: E731
        per = {ab: [int(x) for x in open(os.path.join(exc[0], 'R%d_%d' % ab, 'exc.txt')).read().split()] for ab in have}
        opn = sorted(c for v in per.values() for c in v if c not in exc[2])
        src += ['/-- the exception codes without a proof of decidability -/',
                'def openCodes : List (List Nat) := %s' % [fields(c) for c in opn], '',
                'theorem all_cons {P : List Nat → Prop} {a : List Nat} {l : List (List Nat)} (ha : P a)',
                '    (hl : ∀ e ∈ l, P e) : ∀ e ∈ a :: l, P e := by',
                '  intro e he', '  rcases List.mem_cons.1 he with rfl | h', '  · exact ha', '  · exact hl e h', '',
                'theorem all_nil {P : List Nat → Prop} : ∀ e ∈ ([] : List (List Nat)), P e := by',
                '  intro e he', '  cases he', '',
                'theorem all_append {P : List Nat → Prop} {l1 l2 : List (List Nat)} (h1 : ∀ e ∈ l1, P e)',
                '    (h2 : ∀ e ∈ l2, P e) : ∀ e ∈ l1 ++ l2, P e := by',
                '  intro e he', '  rcases List.mem_append.1 he with h | h', '  · exact h1 e h', '  · exact h2 e h', '']
        for (a, b) in have:
            term = 'all_nil'
            for c in reversed(per[(a, b)]):
                term = 'all_cons (P := fun e => DecOn 1 (tableOf e)) (%s) (%s)' % (
                    'Exc.d%d' % c if c in exc[2] else 'hopen _ (by decide)', term)
            src += ['theorem hexc%d_%d (hopen : ∀ e ∈ openCodes, DecOn 1 (tableOf e)) :' % (a, b),
                    '    ∀ e ∈ R%d_%d.excAll, DecOn 1 (tableOf e) :=' % (a, b), '  %s' % term, '']
        src += ['theorem hexcAt%d (hopen : ∀ e ∈ openCodes, DecOn 1 (tableOf e)) :' % n,
                '    ∀ e ∈ exc%d, DecOn 1 (tableOf e) := all_nil' % n, '']
        for k in range(n - 1, -1, -1):
            a, b = have[k]
            src += ['theorem hexcAt%d (hopen : ∀ e ∈ openCodes, DecOn 1 (tableOf e)) :' % k,
                    '    ∀ e ∈ exc%d, DecOn 1 (tableOf e) :=' % k,
                    '  all_append (hexc%d_%d hopen) (hexcAt%d hopen)' % (a, b, k + 1), '']
        src += ['/-- No universal reversible machine with at most 4 states and 2 symbols, provided halting is decidable for',
                '    the %d codes in `openCodes`%s. -/' % (len(opn), ' and the hypothesis `hyp` on the other first rows holds'
                                                          if missing else ''),
                'theorem no_URTM42_open%s' % hyp,
                '    (hopen : ∀ e ∈ openCodes, DecOn 1 (tableOf e)) {U : List Quint} (hdet : Spec.Deterministic U)',
                '    (hrev : Spec.Reversible U) (h4 : Spec.NStates U ≤ 4) (h2 : Spec.NSyms U = 2) :',
                '    ¬ Spec.IsUTMStrict U :=',
                '  no_URTM42 %s(hexcAt0 hopen) hdet hrev h4 h2' % ('hyp ' if missing else ''), '']
        tail.append('#print axioms URTM.Cover.Top.no_URTM42_open')
        if not opn and not missing:
            src += ['/-- No universal reversible Turing machine with at most 4 states and 2 symbols: a deterministic and',
                    '    reversible quintuple table with at most 4 states and exactly 2 symbols is not strictly universal. -/',
                    'theorem no_URTM42_all {U : List Quint} (hdet : Spec.Deterministic U)',
                    '    (hrev : Spec.Reversible U) (h4 : Spec.NStates U ≤ 4) (h2 : Spec.NSyms U = 2) :',
                    '    ¬ Spec.IsUTMStrict U :=',
                    '  no_URTM42_open all_nil hdet hrev h4 h2', '']
            # one walk over the whole proof is enough: the unconditional theorem uses all the others
            tail = ['#check @URTM.Cover.Top.no_URTM42_all', '#print axioms URTM.Cover.Top.no_URTM42_all']
    src += ['end URTM.Cover.Top', ''] + tail + ['']
    open(out, 'w').write('\n'.join(src))
    print('first rows kept', len(kept), 'given', n, 'as hypothesis', len(missing))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
