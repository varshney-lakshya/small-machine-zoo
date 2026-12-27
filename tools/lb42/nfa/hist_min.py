"""hist_min.py CODE DFA.txt RULE OUT.json [SEED [ROUNDS]] -- make a certificate of hist_cert.py smaller by merging
labels greedily: two labels of one side are merged when the linear program stays feasible (experiment, layer 3).
OUT.json is rewritten after every accepted merge; OUT.json.cls holds the merges (to resume or to reproduce)."""
import json
import random
import sys
import time

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import hist_cert as H


def main(argv):
    code, DF, rule, out = int(argv[1]), H.load_dfas(argv[2]), argv[3], argv[4]
    seed = int(argv[5]) if len(argv) > 5 else 0
    rounds = int(argv[6]) if len(argv) > 6 else 3
    rnd = random.Random(seed)
    cls = {}
    C = H.solve(code, DF, rule, out, verbose=False)
    if C is None:
        print('the starting rule is infeasible')
        return 20
    t0 = time.time()
    tried = 0

    def size(C):
        return C['nL'] * C['nR']
    print('start states %d %d alive %d' % (C['nL'], C['nR'], C['_alive']), flush=True)
    for rd in range(rounds):
        before = size(C)
        for X in 'LR':
            labs = sorted(set(x for x in C['_labels'][X] if x not in ('U', 'J')), key=repr)
            rnd.shuffle(labs)
            kept = []
            for lab in labs:
                done = False
                for k in kept:
                    trial = dict(cls)
                    for key, val in list(trial.items()):
                        if key[0] == X and val == lab:
                            trial[key] = k
                    trial[(X, lab)] = k
                    tried += 1
                    C2 = H.solve(code, DF, rule, None, verbose=False, cls=trial)
                    if C2 is not None:
                        cls, C, done = trial, C2, True
                        json.dump({k2: v for k2, v in C.items() if not k2.startswith('_')}, open(out, 'w'))
                        json.dump([[k2[0], repr(k2[1]), repr(v)] for k2, v in cls.items()], open(out + '.cls', 'w'))
                        break
                if not done:
                    kept.append(lab)
            print('round %d side %s: classes %d states %d %d alive %d (%d programs, %.0fs)' % (
                rd, X, len(kept), C['nL'], C['nR'], C['_alive'], tried, time.time() - t0), flush=True)
        if size(C) == before:
            break
    wm = max([x[3] for x in C['tL']] + [x[3] for x in C['tR']])
    print('final states %d %d alive %d max weight %d G %d' % (C['nL'], C['nR'], C['_alive'], wm, C['G']), flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
