#!/bin/bash
# same_images.sh WORK IMAGES LOG: assemble the three listings of WORK (router.tsv, routeru.tsv, deflate.tsv) and compare the four images with
# those in the directory IMAGES (s4/image/). One line per image, on the output and at the end of LOG. Exit 1 if an image differs.
set -euo pipefail
work=$(cd "$1" && pwd); images=$(cd "$2" && pwd); log=$(cd "$(dirname "$3")" && pwd)/$(basename "$3"); cd "$(dirname "$0")"
for p in router:lengths-router.tsv routeru:lengths-router.tsv deflate:lengths.tsv; do
  python3 asm.py image "$work/${p%%:*}.tsv" "${p##*:}" "$work/${p%%:*}" > /dev/null
done
n=0; bad=0
for i in "$images"/*.bin; do
  n=$((n + 1)); b=$(basename "$i")
  if cmp -s "$work/$b" "$i"; then echo "S4-MASTER image $b equal"; else bad=1; echo "S4-MASTER image $b DIFFERS"; fi
done > "$work/images.txt"
[ "$n" = 4 ] || { bad=1; echo "S4-MASTER images: $n, not 4" >> "$work/images.txt"; }
tee -a "$log" < "$work/images.txt"
exit "$bad"
