#!/bin/bash
# row 836 (PREDICTIONS-T-DNRULES): compile each fixture to <f>.O0.ll by probes/sudo/CMD.txt's O0 command. Run from this directory.
set -e
cd "$(dirname "$0")"
for f in or1 pe pe2 ip; do
  clang -O0 -g -S -emit-llvm -fno-discard-value-names -Xclang -disable-O0-optnone -fdebug-prefix-map="$PWD"=. -o "$f.O0.ll" "$f.c"
done
echo "build_ll: 4 files"
