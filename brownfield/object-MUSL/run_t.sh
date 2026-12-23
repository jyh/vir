#!/bin/bash
# STATUS-vir row 833 (a survey reading): extract, compile at O0 by the campaign's recipe (object-STRLCPY/CMD.txt), run T in its
# 16 default modes (tools/t_modes.py). Run from this directory: bash run_t.sh
set -u
here=$(pwd)
python3 -I extract_musl.py . || exit 2
for f in dn_expand inet_pton; do
  clang -O0 -g -S -emit-llvm -fno-discard-value-names -Xclang -disable-O0-optnone -fdebug-prefix-map="$here"=. \
    -o $f.O0.ll $f.c > $f.cc.out 2>&1
  echo "$f clang rc=$? warning-lines=$(grep -c warning $f.cc.out)"
  python3 -I ../tools/t_modes.py ../tools/llvm2s1.py $f.O0.ll > T-$f.out 2>&1
  echo "$f T rc=$? $(tail -1 T-$f.out)"
done
