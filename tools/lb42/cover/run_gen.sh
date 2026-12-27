#!/bin/bash
# run_gen.sh : the Lean files of the whole (4,2) cover (generator only).  Output in out/, marker out/DONE.gen / out/FAILED.gen.
cd "$(dirname "$0")" || exit 1
export LB42TOOLS="$PWD/tools" MAXCELLS=1100 CELLUNIT=8 PIECECELLS=4000
rm -f enum/enum42
exec bash enum/gen_all.sh "$PWD/out" URTMMeta.Cv42 "${PAR:-20}" 200 500 "$PWD/table.txt" "$PWD/base"
