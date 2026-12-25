#!/bin/bash
# STATUS-vir row 887: compile each survey object at -O0 by the campaign's recipe (object-MUSL/run_t.sh's clang line).
# usage: bash build_887.sh <obj dir> <brownfield dir>
set -u
O=$1; B=$2
cp "$B/object-MUSL/inet_pton.c.v1.1.7.upstream" "$O/musl_inet_pton_v117.c"
cp "$B/object-MUSL/inet_pton.c.v1.1.8.upstream" "$O/musl_inet_pton_v118.c"
cd "$O" || exit 9
here=$(pwd)
clang --version | head -1
for c in *.c; do
  f=${c%.c}
  clang -O0 -g -S -emit-llvm -fno-discard-value-names -Xclang -disable-O0-optnone -fdebug-prefix-map="$here"=. \
    -o "$f.O0.ll" "$c" > "$f.cc.out" 2>&1
  rc=$?
  printf '%-34s clang rc=%s warning-lines=%s defines=%s\n' "$f" "$rc" "$(grep -c warning "$f.cc.out")" \
    "$(grep -c '^define ' "$f.O0.ll" 2>/dev/null)"
done
