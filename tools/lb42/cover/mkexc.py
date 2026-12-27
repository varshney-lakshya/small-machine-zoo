"""mkexc.py -- the Lean module with decidability of halting for single codes from annotated certificates (T35)
(generator only; the Lean kernel checks every certificate).

  mkexc.py OUT.lean CLOSED.txt CERT.json [CERT.json ...]

Every CERT.json is a certificate for its own code (annot_cert.py format, e.g. written by nfa/leafcert.py).  For each
one that passes annot_cert.valid the module gets
  theorem URTM.Cover.Exc.d<code> : DecOn 1 (tableOf <the 8 fields of the code>)
and the code is written to CLOSED.txt.
"""
import json
import os
import sys

sys.path.insert(0, os.environ.get('LB42TOOLS', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')))
import annot_cert as A  # noqa: E402
from ghost_cert import decode  # noqa: E402


def main(argv):
    out, closed = argv[1], argv[2]
    src = ['import URTMMeta.Annot', 'import URTMMeta.Enum42', '', 'namespace URTM.Cover.Exc',
           'open URTM URTM.TwoState URTM.Meta URTM.Spec URTM.Drift URTM.Strata URTM.Refine URTM.Weighted URTM.Ghost',
           'open URTM.Annot URTM.Cover', '', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 1000000',
           'set_option Elab.async false', '']
    done = []
    for f in argv[3:]:
        J = json.load(open(f))
        code = J['code']
        C = A.convert(J)
        if C is None or not A.valid(decode(code), C):
            print('skipped (not valid)', f)
            continue
        fields = [(code >> (5 * (7 - i))) & 31 for i in range(8)]
        defs = A.lean_defs('X%d' % code, code, C)
        src += [defs[defs.index('def X%d.C' % code):], '',
                'theorem d%d : DecOn 1 (tableOf %s) :=' % (code, fields),
                '  decOn_ncert (σ := 1) (C := X%d.C) (by decide +kernel)' % code, '']
        done.append(code)
    src += ['end URTM.Cover.Exc', ''] + ['#print axioms URTM.Cover.Exc.d%d' % c for c in done] + ['']
    open(out, 'w').write('\n'.join(src))
    open(closed, 'w').write(''.join('%d\n' % c for c in sorted(done)))
    print('theorems', len(done))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
