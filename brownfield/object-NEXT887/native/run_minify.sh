#!/bin/bash
# row 887: build v1.7.10 and v1.7.11's extracted cJSON_Minify with ASan, run each input with a 3 s bound (no `timeout` on this
# box: background + kill), print rc and the first ASan line or HANG. usage: bash run_minify.sh <obj dir> <out dir>
set -u
O=$1; N=$2
cd "$N" || exit 9
for v in v1710 v1711; do
  clang -O0 -g -fsanitize=address -o "minify_$v" drive_minify.c "$O/cjson_minify_$v.c" > "build_$v.out" 2>&1
  echo "build $v rc=$?"
done
run() {
  v=$1; label=$2; input=$3
  "./minify_$v" "$input" > "run.out" 2>&1 &
  pid=$!
  k=0
  while kill -0 $pid 2>/dev/null && [ $k -lt 30 ]; do sleep 0.1; k=$((k+1)); done
  if kill -0 $pid 2>/dev/null; then
    kill $pid; wait $pid 2>/dev/null
    printf '%-6s %-34s HANG (alive after 3 s, killed)\n' "$v" "$label"
  else
    wait $pid; rc=$?
    printf '%-6s %-34s rc=%s %s\n' "$v" "$label" "$rc" "$(grep -m1 -E 'ERROR: AddressSanitizer|^OUT\[' run.out | cut -c1-90)"
  fi
}
for v in v1710 v1711; do
  run $v 'control: {"a" : 1}' '{"a" : 1}'
  run $v 'string ending in a backslash' '"\'
  run $v 'unterminated /* comment' '/*'
  run $v 'a lone / then a letter' '/a'
done
# the binaries and their debug bundles carry build paths: never kept
find . -depth \( -path './minify_v17*' -o -name run.out \) -delete
