# No four-state, two-symbol reversible Turing machine is strictly universal

## Statement

```lean
theorem URTM.Cover.Top.no_URTM42_all {U : List Quint} (hdet : Spec.Deterministic U)
    (hrev : Spec.Reversible U) (h4 : Spec.NStates U ≤ 4) (h2 : Spec.NSyms U = 2) :
    ¬ Spec.IsUTMStrict U
```

The theorem is in the module `URTMMeta.Cx.Top`. `IsUTMStrict` is the
definition in
[Strict.lean](../legacy/small-urtm/lean-meta/URTMMeta/Strict.lean): the
encoding of an input must be an instantaneous description (ID) of the
universal machine itself. The theorem does not cover the weaker predicate
`IsUTM`, which does not require this. The case of four states
and two symbols for `IsUTM` is not settled here.

## Proof

1. If halting from the finite IDs over the two symbols is decidable, then the
   table does not satisfy `IsUTMStrict` (`Lower42.lean`).
2. Quintuples whose target is not a source state are removed, and states are
   renamed. This leaves 4,545,793 normal forms (`Code42.lean`, `Cover42.lean`,
   `Sym42.lean`, `Canon42.lean`, `Enum42.lean`). The number was obtained by the
   generator; the theorem uses only that the enumeration in Lean is complete.
3. For each normal form a certificate is checked by the kernel. It gives a
   potential, defined through finite automata that read the two halves of the
   tape, that does not increase until the machine halts or reaches a
   situation from which it never halts. This bounds the tape.

| Certificates | Normal forms | Soundness theorem |
|---|---:|---|
| Checked in batches | 4,545,599 | `Ghost.lean`, `GPack.lean` |
| Large, checked in parts | 174 | `TPack.lean` |
| Annotated (nondeterministic automata) | 20 | `Annot.lean` |

## Files

The general theorems are in this repository, in
[legacy/small-urtm/lean-meta/URTMMeta](../legacy/small-urtm/lean-meta/URTMMeta).
The 13,356 generated modules with the certificates (about 1.2 GB) are in the
archive `urtm42-generated-lean.tar.zst` of the
[release urtm42-2026-12-27](https://github.com/yokoyama-lab/small-machine-zoo/releases/tag/urtm42-2026-12-27).
The archive has SHA-256
`2c4e6fe9292b644fe63caa21b4a87dae2bbd03f36fc5574980c9ac912737128d`.
The file `urtm42-sha256.txt` of the release lists the SHA-256 of all 13,410
modules of this project on which the theorem depends (SHA-256 of the list:
`f85d9fbe0efd3ca6777b52e19d58549e9324d8facc076e749abd32e171fc965b`).
The generator and its inputs are in
[tools/lb42/cover](../tools/lb42/cover/README.md).
Comments in the Lean files are in Japanese.

## Build

From the root of the repository, at the tag of the release:

```sh
curl -LO https://github.com/yokoyama-lab/small-machine-zoo/releases/download/urtm42-2026-12-27/urtm42-generated-lean.tar.zst
curl -LO https://github.com/yokoyama-lab/small-machine-zoo/releases/download/urtm42-2026-12-27/urtm42-sha256.txt
tar --zstd -xf urtm42-generated-lean.tar.zst -C legacy/small-urtm
(cd legacy/small-urtm && sha256sum -c --quiet ../../urtm42-sha256.txt)
cd legacy/small-urtm/lean-meta
lake exe cache get
LEAN_NUM_THREADS=4 lake build URTMMeta.Cx.Top
```

The last command prints the statement and the axioms. **The build is long.**
Ours took about 280 hours, as the sum of the elapsed times of the modules, on
several machines. A few modules need 10 GB of memory or more, so the number of
threads must be chosen with care. The build products take about 60 GB. The
modules are not part of `tools/verify.py`.

To check only the general theorems:

```sh
lake build URTMMeta.Enum42 URTMMeta.TPack URTMMeta.Annot
```

## What was checked

- The complete build finished on 20 December 2026 with Lean 4.31.0. The
  theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
- `leanchecker` accepted all 13,410 modules of this project (22 December
  2026). The 1,591 modules of Lean, Mathlib, and other libraries were not
  rechecked.
- The source files contain no `sorry`, `native_decide`, added axioms, or
  options that skip the kernel. Copies in which the proof or a certificate
  was made invalid were rejected.
- The complete build was made in the development repository, whose Lake
  configuration differs from the one here. The 13,410 source files are the
  same. In the layout of this repository, we built the general theorems, the
  20 annotated certificates, and two of the 505 first rows (27 December 2026). The
  complete proof was not rebuilt in this layout.
