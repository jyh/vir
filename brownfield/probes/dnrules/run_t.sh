#!/bin/bash
# row 836 (PREDICTIONS-T-DNRULES): T on each fixture in its 16 default modes (tools/t_modes.py) and the raising line by
# object-MUSL/t_site.py (a trace hook; its limit is printed with each verdict). Run from brownfield/: bash probes/dnrules/run_t.sh
cd "$(dirname "$0")/../.."
echo "T = tools/llvm2s1.py at $(git rev-parse --short=8 HEAD) (working tree: $(git status --porcelain tools/llvm2s1.py | wc -l | tr -d ' ') change(s) to T)"
for f in or1 pe pe2 ip; do
  echo "== $f"
  python3 -I tools/t_modes.py tools/llvm2s1.py "probes/dnrules/$f.O0.ll" | tail -1
  python3 -I tools/t_modes.py tools/llvm2s1.py "probes/dnrules/$f.O0.ll" | sed -n 1p
  python3 -I object-MUSL/t_site.py "$PWD/tools" "probes/dnrules/$f.O0.ll"
done
