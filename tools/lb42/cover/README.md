# Generator of the Lean cover for four states and two symbols

These programs write the Lean files that are described in
[docs/four-state-two-symbol-proof.md](../../../docs/four-state-two-symbol-proof.md).
They are not trusted: every certificate that they write is checked by the
Lean kernel. The generated files (13,356 files, about 1.2 GB) are not in the
Git tree. They are attached to the release `urtm42-2026-12-27`.

`inputs/urtm42-inputs.tgz` (SHA-256
`0263b2d206f00d4cebe1c8fcaa3b5ecd265ba19f551c3f91700d892a24809953`)
contains the certificates, the table from normal forms to certificates, and
copies of the programs. In the unpacked directory (Linux, gcc, Python 3,
`LC_ALL=C`):

```sh
bash run_gen.sh        # out/R<a>_<b>/{F<k>,Join}.lean and exc.txt: 11,786 Lean files (module URTMMeta.Cv42)
bash run_texc.sh       # ext/T<code>/: the 174 large certificates (module URTMMeta.ExT)
mkdir -p nl && LB42TOOLS=tools python3 -I tools/leafcert.py nl ncert closed_n.txt      # the 20 annotated certificates
LB42TOOLS=tools python3 -I enum/mkexc.py N.lean closed.txt nl/<code>.json              # one Lean file for each of them
LB42TOOLS=tools python3 -I enum/mktop.py Top.lean URTMMeta.Cv42 \
  --exc out URTMMeta.Cx.Exc closed_all.txt $(tr ' ' ',' < out/rows.txt)                # the top module
```

Here `closed_all.txt` is the union of `closed_t.txt` and `closed_n.txt`. The
two small files `URTMMeta/ExT/All.lean` and `URTMMeta/Cx/Exc.lean`, and
`URTMMeta/Cx/ExN/All.lean`, only import other modules; take them from the
release archive.

Before this release, the programs in this archive were run for five first
rows (36 files), one large certificate, one annotated certificate, and the
top module, and the output agreed with the files of the release archive. The
complete set was not regenerated from this archive.

| File | Purpose |
|---|---|
| `enum42.c` | Lists the normal forms (`Good` in `URTMMeta/Enum42.lean`) |
| `mktable.py` | Assigns a certificate file to each normal form |
| `mkcover.py`, `mkpiece.py` | Write the pieces and join them for each first row |
| `mktexc.py` | Writes the large certificates (`TCert`) |
| `mkexc.py` | Writes the annotated certificates (`NCert`) |
| `mktop.py` | Writes the top module |
| `../ghost_cert.py`, `../annot_cert.py` | Python versions of the certificate conditions |
| `../nfa/` | Search programs for the annotated certificates and an independent checker |
