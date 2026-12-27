#!/bin/bash
# gen_all.sh OUT MODPREFIX PAR T FILELEAVES TABLE BASE  -- the Lean files of the whole (4,2) cover, one directory
# per first row kept by the enumeration (generator only; the Lean build is the check).
#   OUT/R<a>_<b>/{F<k>.lean, Join.lean}, OUT/Top.lean, OUT/log/<a>_<b>.txt, OUT/DONE.gen or OUT/FAILED.gen
# BASE holds families/ and the certificate directories that TABLE refers to; ghost_cert.py is taken from $LB42TOOLS.
H=$(cd "$(dirname "$0")" && pwd); out=$1; mod=$2; par=$3; T=$4; FL=$5; table=$6; base=$7
mkdir -p "$out/log" "$out/leaves"; rm -f "$out/DONE.gen" "$out/FAILED.gen"
[ -x "$H/enum42" ] || gcc -O2 -o "$H/enum42" "$H/enum42.c" || exit 2
export H out mod T FL table base MAXCELLS CELLUNIT PIECECELLS PYTHONPATH="$LB42TOOLS"
one() {
  a=$1; b=$2; k=$((a * 25 + b))
  [ -f "$out/log/${a}_$b.ok" ] && return 0
  "$H/enum42" list $k > "$out/leaves/$k.txt" || return 1
  rm -rf "$out/R${a}_$b"
  python3 -I "$H/mkcover.py" "$out/R${a}_$b" "$mod.R${a}_$b" "$T" "$a,$b" --ns "URTM.Cover.R${a}_$b" \
    --leaves "$out/leaves/$k.txt" --file-leaves "$FL" --table "$table" --table-base "$base" --max-cells "${MAXCELLS:-0}" --cell-unit "${CELLUNIT:-0}" --piece-cells "${PIECECELLS:-0}" \
    "$base/families/d_len.txt" > "$out/log/${a}_$b.txt" 2>&1 || { echo "FAILED $a $b" >> "$out/FAILED.list"; return 1; }
  touch "$out/log/${a}_$b.ok"
}
export -f one
rm -f "$out/FAILED.list"
PYTHONPATH="$LB42TOOLS:$H" python3 -I -c '
import sys
sys.path[:0] = sys.argv[1:3]
import mkpiece as M
for a in range(25):
    for b in range(25):
        if M.ok_row([], a, b): print(a, b)' "$LB42TOOLS" "$H" > "$out/rows.txt" || exit 2
xargs -P "$par" -L 1 bash -c 'one $0 $1' < "$out/rows.txt"
n=$(ls "$out/log" | grep -c '\.ok$')
if [ "$n" = "$(wc -l < "$out/rows.txt" | tr -d ' ')" ] && [ ! -s "$out/FAILED.list" ]; then
  PYTHONPATH="$LB42TOOLS:$H" python3 -I "$H/mktop.py" "$out/Top.lean" "$mod" $(tr ' ' ',' < "$out/rows.txt") > "$out/log/top.txt" 2>&1 \
    && echo "DONE $n" > "$out/DONE.gen" || echo "FAILED top" > "$out/FAILED.gen"
else echo "FAILED $n" > "$out/FAILED.gen"; fi
