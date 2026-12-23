#!/bin/bash
# STATUS-vir row 834 (PRICE-MUSL-DNEXPAND): write the five variants, compile at O0 (object-STRLCPY/CMD.txt's command), run T in
# its 16 default modes and the trace hook on each. Run from this directory: bash run_t_834.sh
set -u
here=$(pwd)
python3 -I variants_834.py . || exit 2
for f in dn_expand_fixed dn_expand_a dn_expand_fixed_a dn_expand_a2 dn_expand_fixed_a2 dn_expand_fixed_a3; do
  clang -O0 -g -S -emit-llvm -fno-discard-value-names -Xclang -disable-O0-optnone -fdebug-prefix-map="$here"=. \
    -o $f.O0.ll $f.c > $f.cc.out 2>&1
  echo "$f clang rc=$? warning-lines=$(grep -c warning $f.cc.out)"
  python3 -I ../tools/t_modes.py ../tools/llvm2s1.py $f.O0.ll > T-$f.out 2>&1
  echo "$f T rc=$? $(tail -1 T-$f.out)"
  (cd .. && python3 -I object-MUSL/t_site.py "$PWD/tools" object-MUSL/$f.O0.ll 2>&1 | grep -F -e 'first Reject' -e 'no Reject')
done
