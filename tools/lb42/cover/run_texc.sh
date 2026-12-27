#!/bin/bash
# run_texc.sh : the Lean files (TCert, strips) for the exception leaves whose table certificate is too large for a
# piece.  Output ext/T<code>/{C,B<k>,J}.lean, logs tlog/, marker DONE.texc.  Generator only.
cd "$(dirname "$0")" || exit 1
export LB42TOOLS="$PWD/tools"
mkdir -p ext tlog; rm -f DONE.texc
xargs -P "${PAR:-20}" -I{} sh -c 'python3 -I enum/mktexc.py ext URTMMeta.ExT tlog/closed_{}.txt table.txt base {} > tlog/{}.log 2>&1' < big174.txt
cat tlog/closed_*.txt | sort -n > closed_t.txt
wc -l < closed_t.txt > DONE.texc
