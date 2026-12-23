#!/bin/bash
# t542_mutants.sh — row 542 (PREDICTIONS-T-SUDO TS6): the three one-line mutants of T, each with ONE of G6a, G7, G8 undone.
# usage: bash tools/t542_mutants.sh <outdir>      (run from brownfield/; writes <outdir>/T_M-<g>.py and prints each run)
# Each mutant must differ from tools/llvm2s1.py in exactly one line (checked; rc 4 otherwise). For each mutant, T is run in all 16
# modes (tools/t_modes.py) on the five probes/sudo fixtures and the four narrowed sudo files, and the outcomes are printed as counts
# per message, so the score is read from the run, never typed here.
set -u
out=${1:?usage: t542_mutants.sh <outdir>}
mkdir -p "$out"
T=tools/llvm2s1.py
sed 's/^            if region_ty\.get(a_\[1\]) is None:   # row 542 G6a.*$/            if False:/' "$T" > "$out/T_M-G6a.py"
sed "s/^            if m\.group(1) == 'ptr' and pv\[0\] in ('ptr', 'nptr') and pv\[1\] in ptr_params:\$/            if False:/" "$T" > "$out/T_M-G7.py"
sed "s/^                nullable\.append(nm_\.group(1))   # G8's guard line.*\$/                pass/" "$T" > "$out/T_M-G8.py"
for g in G6a G7 G8; do
    n=$(diff "$T" "$out/T_M-$g.py" | grep -c '^>')
    if [ "$n" != 1 ]; then echo "t542_mutants: M-$g changes $n lines, not 1"; exit 4; fi
    echo "== M-$g: one line: $(diff "$T" "$out/T_M-$g.py" | grep '^>' | sed 's/^> *//')"
    for f in probes/sudo/g6a_diff probes/sudo/g6a_wide probes/sudo/g7_ret probes/sudo/g8_null probes/sudo/g8_deref \
             object-SUDO/unescape_one object-SUDO/unescape_one_fixed object-SUDO/unescape_one_m1 object-SUDO/unescape_one_m2; do
        python3 -I tools/t_modes.py "$out/T_M-$g.py" "$f.O0.ll" > "$out/M-$g.$(basename "$f").out"
        echo "-- M-$g $(basename "$f"): $(tail -1 "$out/M-$g.$(basename "$f").out")"
        grep 'REJECTED' "$out/M-$g.$(basename "$f").out" | sed 's/^.*REJECTED: //' | sort | uniq -c
    done
done
