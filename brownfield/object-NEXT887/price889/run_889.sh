#!/bin/bash
# STATUS-vir row 889 (PRICE-MBEDTLS-PSK, no Lean): from brownfield/: bash object-NEXT887/price889/run_889.sh
# Writes obj/ (the S1/S2 stand-ins of the kit's two mbedTLS extracts and their -O0 IR) and the *.out files beside this script.
# T is ../../tools/llvm2s1.py at the checkout's HEAD; the modes are reach_887.py's (D16, REC, WIDE).
set -u
cd "$(dirname "$0")" || exit 9
mkdir obj || exit 8
python3 -I standin_889.py ../obj obj > standin.out 2>&1; echo "standin rc=$?"
( cd obj && here=$(pwd) && clang --version | head -1 && for c in *.c; do f=${c%.c}
    clang -O0 -g -S -emit-llvm -fno-discard-value-names -Xclang -disable-O0-optnone -fdebug-prefix-map="$here"=. \
      -o "$f.O0.ll" "$c" > "$f.cc.out" 2>&1
    printf '%-34s clang rc=%s warning-lines=%s defines=%s\n' "$f" "$?" "$(grep -c warning "$f.cc.out")" \
      "$(grep -c '^define ' "$f.O0.ll" 2>/dev/null)"; done ) > build.out 2>&1; echo "build rc=$?"
python3 -I ../reach_887.py ../.. ../obj/mbedtls_psk_hint_v270.O0.ll ../obj/mbedtls_psk_hint_v272.O0.ll \
  obj/mbedtls_psk_hint_v270__S1.O0.ll obj/mbedtls_psk_hint_v270__S2.O0.ll \
  obj/mbedtls_psk_hint_v272__S1.O0.ll obj/mbedtls_psk_hint_v272__S2.O0.ll > reach.out 2>&1; echo "reach rc=$?"
