#!/bin/bash
# STATUS-vir row 863 (M2's object): compile dn_expand_m2.c at O0 (run_t.sh's command, object-STRLCPY/CMD.txt's), run T in its 16
# modes with the four musl rules (t_modes_837.py), and write the hardened TL file by row 838's flag line.
# Run from this directory, after python3 -I tools/mk_musl_m2.py (from brownfield/): bash run_t_863.sh > run_t_863.out
set -u
here=$(pwd)
f=dn_expand_m2
clang -O0 -g -S -emit-llvm -fno-discard-value-names -Xclang -disable-O0-optnone -fdebug-prefix-map="$here"=. \
  -o $f.O0.ll $f.c > $f.cc.out 2>&1
echo "$f clang rc=$? warning-lines=$(grep -c warning $f.cc.out)"
cd .. || exit 2
echo "== object-MUSL/$f.O0.ll"
python3 -I object-MUSL/t_modes_837.py tools/llvm2s1.py object-MUSL/$f.O0.ll
echo "t_modes_837 rc=$?"
python3 -I tools/llvm2s1.py object-MUSL/$f.O0.ll --layer --no-default --cap-var --movechk --poison-join --heap-cap --out-tag \
  --gep-chain --one-region base:end,src --ptr-eq --int-phi --live-load --lean Brownfield/TL_${f}_mcvj.lean --name ${f}_mcvj
echo "TL rc=$? $(wc -c < Brownfield/TL_${f}_mcvj.lean) bytes"
