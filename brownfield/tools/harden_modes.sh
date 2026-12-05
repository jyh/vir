#!/bin/bash
# row 730 price input: T's outcome per object .ll in the modes that matter: the proof chain's (layer, nodefault) with
# poison and movechk off, and the hardened (poison on, movechk on). Read-only; prints one line per file.
# usage: bash tools/harden_modes.sh   (any cwd; the tree is this script's parent directory's parent)
cd "$(dirname "$0")/.." || exit 2
n=0
for f in $(ls object*/*.ll 2>/dev/null | sort); do
  n=$((n+1))
  out=$(python3 -I tools/t_modes.py tools/llvm2s1.py "$f" 2>&1)
  base=$(printf '%s\n' "$out" | grep -F '(False, True, True) movechk=False:' | sed -e 's/.*movechk=False: //' | cut -c1-60)
  hard=$(printf '%s\n' "$out" | grep -F '(True, True, True) movechk=True:' | sed -e 's/.*movechk=True: //' | cut -c1-90)
  dflt=$(printf '%s\n' "$out" | grep -F '(False, False, False) movechk=False:' | sed -e 's/.*movechk=False: //' | cut -c1-40)
  hdef=$(printf '%s\n' "$out" | grep -F '(True, False, False) movechk=True:' | sed -e 's/.*movechk=True: //' | cut -c1-90)
  printf '%s\tchain=%s\tchain+hard=%s\tdefault=%s\tdefault+hard=%s\n' "$f" "${base:-?}" "${hard:-?}" "${dflt:-?}" "${hdef:-?}"
done
echo "files=$n"
