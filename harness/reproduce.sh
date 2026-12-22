#!/bin/bash
# vir: re-derive EVERY committed count file from the arms' artifacts and diff (STATUS-vir row 30).
# rc 0 = every file reproduces byte-for-byte; rc 1 = a named file does not; rc 2 = an input is missing.
# Usage: harness/reproduce.sh [MOJAVE_ROOT]   (a dir holding clones of vir-metaprl and vir-arm-tools; both are read at pinned shas)
# LIMIT, printed with the verdict: it re-derives what count.py extracts. It does not rebuild Lean (judge a
# build by its saltbuild EXIT line) and does not re-run MetaPRL's verdict.sh; rows marked Q stay Q.
set -u
V=$(cd "$(dirname "$0")/.." && pwd)
M0=${1:-$HOME/projects/claude/seats/mojave}
C="$V/harness/count.py"
[ -d "$V/lean" ] && [ -d "$M0/vir-metaprl" ] || { echo "REPRODUCE MISSING-INPUT lean=$V/lean metaprl=$M0"; exit 2; }
# FINDINGS V-F2: the MetaPRL arm is read at PINNED commits, never from its working tree (which carries
# uncommitted edits). Both repos are cloned at the pins into a scratch dir; override with the env vars.
METAPRL_SHA=${METAPRL_SHA:-81e0317b0c2b356491cffcb06f771d89a524761f}
# Since 2026-11-01 the arm's tools are a snapshot INSIDE the metaprl branch (theories/vir/vir-arm-tools), so one pin covers
# both. TOOLS_SHA, if set, reads a separate vir-arm-tools clone instead (the layout before the snapshot).
M=$(mktemp -d "${TMPDIR:-/tmp}/vir-repro-mj.XXXXXX")
# The scratch dir is removed at EVERY exit (the helm @112,040,858: 86 leaked dirs, 11-01..11-25). VIR_REPRO_KEEP=1 keeps it for
# debugging and prints its path. Selftest ARM72 deletes the line tagged below as its mutant.
trap 'if [ -n "${VIR_REPRO_KEEP:-}" ]; then echo "REPRODUCE KEPT $M" >&2; else find "${M:?}" -delete 2>/dev/null; fi' EXIT  # VIR-REPRO-TRAP
git clone -q --no-checkout "$M0/vir-metaprl" "$M/vir-metaprl" 2>/dev/null && git -C "$M/vir-metaprl" checkout -q "$METAPRL_SHA" 2>/dev/null \
  || { echo "REPRODUCE MISSING-INPUT vir-metaprl at $METAPRL_SHA (from $M0/vir-metaprl)"; exit 2; }
if [ -n "${TOOLS_SHA:-}" ]; then
  git clone -q --no-checkout "$M0/vir-arm-tools" "$M/vir-arm-tools" 2>/dev/null && git -C "$M/vir-arm-tools" checkout -q "$TOOLS_SHA" 2>/dev/null \
    || { echo "REPRODUCE MISSING-INPUT vir-arm-tools at $TOOLS_SHA"; exit 2; }
else
  [ -d "$M/vir-metaprl/theories/vir/vir-arm-tools" ] || { echo "REPRODUCE MISSING-INPUT no theories/vir/vir-arm-tools at $METAPRL_SHA"; exit 2; }
  ln -s "$M/vir-metaprl/theories/vir/vir-arm-tools" "$M/vir-arm-tools"
fi
echo "  PINNED   metaprl vir-metaprl@${METAPRL_SHA:0:12} vir-arm-tools@${TOOLS_SHA:-in-tree} (from $M0)"
# row 64 (amend-10, B′): the MetaPRL B′ arm at its own pin, public jyh/metaprl mojave/vir-arm since 2026-11-02 (a fast-forward
# of METAPRL_SHA). B is still read at METAPRL_SHA above, so no B row moves.
BPRIME_SHA=${BPRIME_SHA:-93ff6b7c08b7dc3a88c5de797b82b00cbc507e72}
git clone -q --no-checkout "$M0/vir-metaprl" "$M/bp/vir-metaprl" 2>/dev/null && git -C "$M/bp/vir-metaprl" checkout -q "$BPRIME_SHA" 2>/dev/null \
  || { echo "REPRODUCE MISSING-INPUT vir-metaprl at $BPRIME_SHA (B′)"; exit 2; }
echo "  PINNED   metaprl B′ vir-metaprl@${BPRIME_SHA:0:12}"
# xarch <dest> <repo> <sha> <path...>: `git archive | tar -x`, judged on BOTH stages (kent's read of #148, MED). A pipe's rc
# is its last stage's, so a sha missing from the clone gave git rc 128 and tar rc 0 (0 files): the guard did not fire and
# the row printed DIFF where the header promises rc 2. pipefail inside the subshell scopes it to this pipe. Selftest ARM78.
xarch() ( set -o pipefail; d=$1; g=$2; s=$3; shift 3; mkdir -p "$d" && git -C "$g" archive "$s" "$@" | tar -x -C "$d" )  # VIR-REPRO-XARCH
fail=0; n=0
chk() {  # chk <committed-file> <count.py args...>
  local f=$1; shift; n=$((n+1))
  if [ ! -f "$f" ]; then echo "  MISSING  ${f#$V/}"; fail=1; return; fi
  if python3 "$C" "$@" | cmp -s - "$f"; then echo "  SAME     ${f#$V/}"
  else echo "  DIFF     ${f#$V/}"; python3 "$C" "$@" | diff "$f" - | sed 's/^/           /'; fail=1; fi
}
chk "$V/lean/out/counts.tsv"                    --arm lean --program 1 "$V/lean"
chk "$V/lean/out/counts-program2.tsv"           --arm lean --program 2 "$V/lean"
chk "$V/lean/out/counts-program3.tsv"           --arm lean --program 3 "$V/lean"
chk "$V/harness/metaprl-counts-2026-11-01.tsv"  --arm metaprl --program 1 "$M"
chk "$V/harness/metaprl-counts-program2.tsv"    --arm metaprl --program 2 "$M"
chk "$V/harness/metaprl-counts-program3.tsv"    --arm metaprl --program 3 "$M"
# the spike: branch spike/o95-router of github.com/jyh/x86lean (pins are the rewritten spike shas; old d7e992c = 87a17ab, 7241997 = adbf22f)
SP=${SPIKE:-$HOME/projects/claude/x86lean}
if [ -d "$SP/.git" ]; then chk "$V/harness/compiler-counts.tsv" --arm compiler --sha 87a17abad077cc33eefab5895c786f4f70586a0b --compose "$V/compose" --compose-sha 1740c5678264d216703c39748f496fe99aa27178 "$SP"
  # row 53: the two-call cost, at spike adbf22f (old 7241997) (Router/MultiCall.lean) + vir ed68a89 (compose/RateLimit.lean)
  chk "$V/harness/compiler-counts-multicall.tsv" --arm compiler --sha adbf22f995d226e700b5d45735cab2b04d509112 --compose "$V/compose" --compose-sha ed68a898723f2ef392ae05ccb97f696898e0695a "$SP"
else echo "  MISSING  spike repo $SP (compiler rows not re-derived)"; fail=1; fi
# amend-10: the Lean B′ mirror (lean/VIRB), read from its own logs
chk "$V/lean/VIRB/out/counts-bp.tsv" --arm leanbp "$V/lean/VIRB"
chk "$V/virp/out/counts-p.tsv" --arm leanp "$V/virp"
# amend-13: layer L1, the Lean arm (l1/VIRL1), read from its own logs AT THE SHA THAT WROTE ITS COUNTS (W3's extension commits
# and their logs must not move L1's close record: the row-45 defect, met again at W3 (i)/(ii)). The sha is DERIVED from git.
L1SHA=$(git -C "$V" log -1 --format=%H -- l1/out/counts-l1.tsv)
xarch "$M/l1at" "$V" "$L1SHA" l1 \
  || { echo "REPRODUCE MISSING-INPUT l1/ at $L1SHA"; exit 2; }
echo "  PINNED   l1/ at its counts commit ${L1SHA:0:12}"
chk "$V/l1/out/counts-l1.tsv" --arm l1 "$M/l1at/l1"
# amend-15: W3 on the Lean arm, one file per extension commit, each read from git at its pinned shas
chk "$V/l1/out/counts-w3-i.tsv"  --arm v3l1 --base b156167 --ext 21c2b97 --prefix l1/VIRL1 "$V"
chk "$V/l1/out/counts-w3-ii.tsv" --arm v3l1 --base 21c2b97 --ext ba9c696 --prefix l1/VIRL1 "$V"
# amend-17: W3 (iii), the BLIND extension (the sum type), on the Lean arm
chk "$V/l1/out/counts-w3-iii.tsv" --arm v3l1 --base 2fccab7 --ext 8c3320f --prefix l1/VIRL1 "$V"
# amend-16: layer L2, the Lean arm (l2/VIRL2), read from its own logs AT THE SHA THAT WROTE ITS COUNTS (derived from git, as L1)
L2SHA=$(git -C "$V" log -1 --format=%H -- l2/out/counts-l2.tsv)
xarch "$M/l2at" "$V" "$L2SHA" l2 \
  || { echo "REPRODUCE MISSING-INPUT l2/ at $L2SHA"; exit 2; }
echo "  PINNED   l2/ at its counts commit ${L2SHA:0:12}"
chk "$V/l2/out/counts-l2.tsv" --arm l2 "$M/l2at/l2"
# amend-16 Y2 = amend-13 W8: L1's definitions unedited from 37c209e to the Lean L2-closed sha
chk "$V/l2/out/counts-w8.tsv" --arm w8 --base 37c209e --ext dc95b53 --prefix l1/VIRL1 "$V"
chk "$V/harness/metaprl-counts-bprime.tsv" --arm metaprlbp "$M/bp"
# chk2 <committed-file> <shell command printing the file>: for count files that are TWO count.py calls concatenated
chk2() {
  local f=$1; shift; n=$((n+1))
  if [ ! -f "$f" ]; then echo "  MISSING  ${f#$V/}"; fail=1; return; fi
  if bash -c "$*" | cmp -s - "$f"; then echo "  SAME     ${f#$V/}"
  else echo "  DIFF     ${f#$V/}"; bash -c "$*" | diff "$f" - | sed 's/^/           /'; fail=1; fi
}
# amend-19: the Lean induction rule, read from l1/ AT ITS COUNTS COMMIT (later l1 logs must not move it), plus I1 by W8
INDSHA=$(git -C "$V" log -1 --format=%H -- l1/out/counts-ind.tsv)
xarch "$M/indat" "$V" "$INDSHA" l1 \
  || { echo "REPRODUCE MISSING-INPUT l1/ at $INDSHA"; exit 2; }
echo "  PINNED   l1/ (amend-19) at its counts commit ${INDSHA:0:12}"
chk2 "$V/l1/out/counts-ind.tsv" "python3 '$C' --arm ind '$M/indat/l1' && python3 '$C' --arm w8 --base d6cb991 --ext 93efc67 --prefix l1/VIRL1 '$V' | sed 's/^w8\tW8\./ind\tIND.I1.W8./'"
# amend-18: layer L3, the Lean arm (l3/VIRL3), at its counts commit; Z1 = W8 over L2 and over L1, dc95b53 -> that commit
L3SHA=$(git -C "$V" log -1 --format=%H -- l3/out/counts-l3.tsv)
xarch "$M/l3at" "$V" "$L3SHA" l3 \
  || { echo "REPRODUCE MISSING-INPUT l3/ at $L3SHA"; exit 2; }
echo "  PINNED   l3/ at its counts commit ${L3SHA:0:12}"
chk "$V/l3/out/counts-l3.tsv" --arm l3 "$M/l3at/l3"
chk2 "$V/l3/out/counts-z1.tsv" "python3 '$C' --arm w8 --base dc95b53 --ext 037dddc --prefix l2/VIRL2 '$V' && python3 '$C' --arm w8 --base dc95b53 --ext 037dddc --prefix l1/VIRL1 '$V' | sed 's/\tW8\./\tW8.l1./'"
# the Lean L4 column (STATUS 168), at the sealed Lean tip's files; W8 from L3-closed to L4-closed on each lower layer
# PINNED 2026-11-30 (RESULTS-18 finding 7): `--arm l4` follows names into the lower layers' sources, and the fixed-width layer
# extended l2 IN PLACE, so a working-tree read moved at bba9714 (rc 1 since #115) while l3/ and l4/'s own sources did not. ERRATA-
# MODINT E1 pinned the six downstream builds; this pins their harness read the same way, at l4's counts commit.
L4SHA=$(git -C "$V" log -1 --format=%H -- l4/out/counts-l4.tsv)
xarch "$M/l4at" "$V" "$L4SHA" l1 l2 l3 l4 \
  || { echo "REPRODUCE MISSING-INPUT l1-l4/ at $L4SHA"; exit 2; }
echo "  PINNED   l1-l4/ at l4's counts commit ${L4SHA:0:12}"
chk "$V/l4/out/counts-l4.tsv" --arm l4 "$M/l4at/l4"
chk2 "$V/l4/out/counts-q1.tsv" "for p in l1:VIRL1 l2:VIRL2 l3:VIRL3; do d=\${p%%:*}; python3 '$C' --arm w8 --base 7f82f94 --ext 4017931 --prefix \$d/\${p##*:} '$V' | sed \"s/\tW8\./\tQ1.\$d.W8./\"; done"
# amend-24 LV9 (STATUS-vir 333; l5/DECLARATIONS-LEAN Addendum 6): the Lean arm's LV9 rows, read from l5/ AT THEIR COUNTS COMMIT
# (a later lv9 log must not move them; the sha is DERIVED from git, as L1-L3).
LV9SHA=$(git -C "$V" log -1 --format=%H -- l5/out/counts-lv9.tsv)
if [ -z "$LV9SHA" ]; then n=$((n+1)); echo "  MISSING  l5/out/counts-lv9.tsv (never committed)"; fail=1
else
  xarch "$M/lv9at" "$V" "$LV9SHA" l5/logs l5/out \
    || { echo "REPRODUCE MISSING-INPUT l5/ at $LV9SHA"; exit 2; }
  echo "  PINNED   l5/ (LV9) at its counts commit ${LV9SHA:0:12}"
  chk "$V/l5/out/counts-lv9.tsv" --arm lv9 "$M/lv9at/l5"
fi
# amend-24 LV10 (Addendum 10), the Lean arm, at the commit that wrote counts-lv10.tsv
LV10SHA=$(git -C "$V" log -1 --format=%H -- l5/out/counts-lv10.tsv)
if [ -z "$LV10SHA" ]; then n=$((n+1)); echo "  MISSING  l5/out/counts-lv10.tsv (never committed)"; fail=1
else
  xarch "$M/lv10at" "$V" "$LV10SHA" l5/logs l5/out \
    || { echo "REPRODUCE MISSING-INPUT l5/ at $LV10SHA"; exit 2; }
  echo "  PINNED   l5/ (LV10) at its counts commit ${LV10SHA:0:12}"
  chk "$V/l5/out/counts-lv10.tsv" --arm lv10 "$M/lv10at/l5"
fi
# amend-24 LV2 + LV4 (STATUS-vir 316; Addendum 7), read from l5/ at the commit that wrote counts-l5.tsv (sources, logs and out/)
L5SHA=$(git -C "$V" log -1 --format=%H -- l5/out/counts-l5.tsv)
if [ -z "$L5SHA" ]; then n=$((n+1)); echo "  MISSING  l5/out/counts-l5.tsv (never committed)"; fail=1
else
  xarch "$M/l5at" "$V" "$L5SHA" l5/VIRL5 l5/logs l5/out \
    || { echo "REPRODUCE MISSING-INPUT l5/ at $L5SHA"; exit 2; }
  echo "  PINNED   l5/ (LV2, LV4) at its counts commit ${L5SHA:0:12}"
  chk "$V/l5/out/counts-l5.tsv" --arm l5 "$M/l5at/l5"
fi
# amend-24 on the MetaPRL arm (STATUS-vir 334; l5/SCORING-METAPRL-L5.md): mojave/vir-l5 at its census sha (row 589), read from a clone
# at the pin, never in place (V-F2); the arm's names for LV3/LV6 (bus 11-14 09:15) passed as the arm gave them.
L5M_SHA=2d9a6c7f0b1fff64b88f3f8f9c7ac111ba824ebb
L5M_BASE=d257d2f29e9c4fa50c7588dab9961c4198267ebc
if git clone -q --no-checkout "$M0/vir-metaprl" "$M/l5m" 2>/dev/null && git -C "$M/l5m" checkout -q "$L5M_SHA" 2>/dev/null; then
  echo "  PINNED   mojave/vir-l5 at ${L5M_SHA:0:12}"
  chk2 "$V/l5/out/metaprl-counts-l5.tsv" "VIR_L5M_CE='ce_tc,ce_typing,ce5_step' VIR_L5M_LV6='triple5_call1,triple5_call2,rtriple5_ret,rtriple5_tail,rtriple5_let,rtriple5_call1' python3 '$C' --arm metaprll5 --base $L5M_BASE --ext $L5M_SHA '$M/l5m'"
else echo "REPRODUCE MISSING-INPUT mojave/vir-l5 at $L5M_SHA"; exit 2; fi
# row 901 (2026-12-08; paper's row 450 NOTE 1 and row 448 NOTE 2): the count files that this script did not check. Each command
# below is the one its record names, and each was re-run against master's files byte for byte before its row was added. The
# MetaPRL rows read git objects from the clone of the arm's tree at METAPRL_SHA above, which holds every pin. Every pin below
# resolves at github.com/jyh/metaprl (probed 2026-12-08) except b1c075d68, 3e533a029 and 05e83b7dc (RESULTS-6's dated notes), so
# the two W3M rows need the arm's own clone, and except 57c5f6c6b and bd4d2a649, the two S2 rows further down (row 909; this
# sentence omitted them until kent's read of #148, NOTE 1; both re-probed at the forge 2026-12-08: no commit found).
# L1 (RESULTS-6 Addendum 1): the arm's L1 tree at be5312958, checked out under a dir named vir-metaprl (the arm reads <dir>/vir-metaprl).
L1M_SHA=be531295885a
mkdir -p "$M/l1m" && git clone -q --no-checkout "$M0/vir-metaprl" "$M/l1m/vir-metaprl" 2>/dev/null \
  && git -C "$M/l1m/vir-metaprl" checkout -q "$L1M_SHA" 2>/dev/null \
  || { echo "REPRODUCE MISSING-INPUT vir-metaprl at $L1M_SHA (L1)"; exit 2; }
chk "$V/harness/metaprl-counts-l1.tsv" --arm metaprll1 "$M/l1m"
# amend-19 induction (RESULTS-9), W3 (ii) and (iii) (RESULTS-6:16-17), L2 (RESULTS-7), L3 (RESULTS-8, the frame's roots and frozen row),
# R6 split by root (RESULTS-8:115), L4 (l4/out/counts-l4m.cmd).
chk "$V/l1/out/counts-indm.tsv" --arm indm --base ec912bd80 --ext 3772fdf7e "$M/vir-metaprl"
chk "$V/l1/out/counts-w3m-ii.tsv" --arm v3l1m --base b1c075d68 --ext 3e533a029 "$M/vir-metaprl"
chk "$V/l1/out/counts-w3m-iii.tsv" --arm v3l1m --base 3e533a029 --ext 05e83b7dc "$M/vir-metaprl"
chk "$V/l2/out/counts-l2m.tsv" --arm metaprll2 --base ec912bd80 --ext 73bd3ac0d "$M/vir-metaprl"
chk2 "$V/l3/out/counts-l3m.tsv" "VIR_L3M_FROZEN='R7=5e5048dad' VIR_L3M_ROOTS='R1=r1_F,r1_U;R2=r2_F_den,r2_U_den,r2;R3=r3;R4=r4;R5=r5_agree,r5_frame;R6=r6,r6_seq;R7=r7_F7;R8=r8_stuck,r8' python3 '$C' --arm metaprll3 --base c80941362 --ext 2d63bef28 '$M/vir-metaprl'"
chk2 "$V/l3/out/counts-l3m-r6-split.tsv" "for r in r6 r6_seq; do VIR_L3M_ROOTS=\"R6=\$r\" python3 '$C' --arm metaprll3 --base c80941362 --ext 2d63bef28 '$M/vir-metaprl' | awk -F'\t' -v r=\$r 'BEGIN{OFS=\"\t\"} \$2==\"L3M.R6.C5tok\" {\$2=\$2\".\"r; print}'; done"
# kent's NOTE 4 on #148: both substitutions must bind, or the .cmd's own `> l4/out/counts-l4m.tsv` would run from the caller's
# cwd and overwrite the tracked file. A rewritten command that still redirects, or does not run count.py by its path on the
# clone, is never run: it reads DIFF.
L4MCMD=$(grep -v '^#' "$V/l4/out/counts-l4m.cmd" | sed "s#python3 harness/count.py#python3 '$C'#; s# DIR > l4/out/counts-l4m.tsv# '$M/vir-metaprl'#")
case "$L4MCMD" in
  *'>'*) l4m= ;;
  *"python3 '$C' "*" '$M/vir-metaprl'") l4m=$L4MCMD ;;  # VIR-REPRO-L4M
  *) l4m= ;;
esac
if [ -n "$l4m" ]; then chk2 "$V/l4/out/counts-l4m.tsv" "$l4m"
else n=$((n+1)); echo "  DIFF     l4/out/counts-l4m.tsv (its .cmd's form drifted: a substitution did not bind, so it was not run)"; fail=1; fi
# amend-23 D5 (deflate/out/counts-d5.cmd): read from deflate/ at add9e60, the sha its .cmd names; deflate/VIRDeflate/Bytes.lean
# (2026-11-15) is later and is not in D5's population.
xarch "$M/d5at" "$V" add9e60 deflate || { echo "REPRODUCE MISSING-INPUT deflate/ at add9e60"; exit 2; }
chk "$V/deflate/out/counts-d5.tsv" --arm deflate "$M/d5at/deflate"
# The L4 Lean counts as SEALED (RESULTS-10:7): below its header line they are l4/out/counts-l4.tsv then l4/out/counts-q1.tsv, both
# checked above, byte for byte.
chk2 "$V/harness/l4-counts-lean.tsv" "head -1 '$V/harness/l4-counts-lean.tsv'; cat '$V/l4/out/counts-l4.tsv' '$V/l4/out/counts-q1.tsv'"
# amend-24 LV1 (Lean) at the L5-closed sha fd80ca4e (l5/LV1-AT-L5-CLOSED.md): W8 on l1-l4 from the L4-closed sha 4017931.
chk2 "$V/l5/out/counts-lv1.tsv" "cd '$V' && for p in l1:VIRL1 l2:VIRL2 l3:VIRL3 l4:VIRL4; do d=\${p%%:*}; python3 '$C' --arm w8 --base 4017931 --ext fd80ca4e --prefix \$d/\${p##*:} . | sed \"s/\tW8\./\tLV1.\$d.W8./\"; done"
# RESULTS-17 NOTE 1 of a non-author read (O88, 2026-12-08): MK4's Lean half as SEALED (sha256/16 4ae5d8b8ed29e6d1, DECLARATIONS-MK),
# re-derived from an archive at 8113ecd. At master the compiler is larger (the modint layer extended it in place), and the same
# command prints another hash there.
xarch "$M/mk4at" "$V" 8113ecd compiler/VIRC s3/S3 l1/VIRL1 l2/VIRL2 l3/VIRL3 l4/VIRL4 \
  || { echo "REPRODUCE MISSING-INPUT compiler/ at 8113ecd"; exit 2; }
chk "$V/harness/mk4-lean-counts.tsv" --arm vircl "$M/mk4at"
# row 909 (2026-12-08): RESULTS-14's MetaPRL surface reading, by the command RESULTS-14:7-11 records, at the arm's export 53e26e5e1
# over the object's base 2d9a6c7f0 (both resolve at github.com/jyh/metaprl). Its figures were read back against RESULTS-14's cells.
chk2 "$V/harness/metaprl-counts-surface.tsv" "VIR_SURF_ROOT=l1_surface_induction VIR_SURF_SAFETY=s2_preservation,s2_progress,s2_safety,s2_determinism VIR_SURF_INLINE=s3_let_atom VIR_SURF_RULES=num_z=r_num_z,num_b0=r_num_b0,num_b1=r_num_b1,num_neg=r_num_neg,a_true=r_true,a_false=r_false,a_prim1=r_not,a_prim2=r_add,a_lam=r_lam_inv,a_fix=r_fix_inv,e_ret=r_ret,e_let=r_let_inv_body,e_eff=r_eff_none,e_app=r_app,e_if=r_if python3 '$C' --arm surfm --base 2d9a6c7f0 --ext 53e26e5e1 '$M/vir-metaprl'"
# row 909 (2026-12-08): MK4's MetaPRL half at S1 (RESULTS-17:13-14: seven roots over pool virc1_) on git archive 3ba8a9b36 theories/vir
# (public), without the arm's replay logs, so its replay row reads UNREPLAYED; S1.C5tok is RESULTS-17's 2,150,722 over 465 rules.
xarch "$M/mk4s1" "$M/vir-metaprl" 3ba8a9b36 theories/vir \
  || { echo "REPRODUCE MISSING-INPUT theories/vir at 3ba8a9b36"; exit 2; }
chk2 "$V/harness/metaprl-counts-mk4-s1.tsv" "VIR_MK4M_POOLS='S1=virc1_' VIR_MK4M_ROOTS='S1=s1_iter,s1_step,s1_stop,s1_start,s1_terminal,flat_out,compile_inv' python3 '$C' --arm vircm '$M/mk4s1'"
# row 909 (2026-12-08): MK4's MetaPRL half at S2, twice (RESULTS-17 Addenda 4 and 6), pool virc1_ + virc2_, without replay logs:
# at 57c5f6c6b with DECLARATIONS-MK Addendum 9's 14 roots (1,380,966 over 387 rules, the provisional reading), and at bd4d2a649
# with Addendum 11's 19 (1,391,035, the reading of record). Neither sha resolves at github.com/jyh/metaprl (branch mojave/vir-s2r
# is the arm's local branch), so these two rows need the arm's own clone, as the W3M rows do.
MK4R14='s2_iter,s2_step,s2_stop,s2_start,s2_terminal,s2_range_start,s2_range_step,s2_range_run,s2_fault,s2_ovf,witer_stop,s2_exit,s2_answer,s2_answer_fits'
for p in "57c5f6c6b:$MK4R14:s2" "bd4d2a649:$MK4R14,s2chk_sound,s2chk_iter,s2chk_exit,s2chk_range,s2chk_answer:s2chk"; do
  sha=${p%%:*}; rest=${p#*:}; roots=${rest%:*}; tag=${rest##*:}
  xarch "$M/mk4$tag" "$M/vir-metaprl" "$sha" theories/vir \
    || { echo "REPRODUCE MISSING-INPUT theories/vir at $sha"; exit 2; }
  chk2 "$V/harness/metaprl-counts-mk4-$tag.tsv" "VIR_MK4M_POOLS='S2=virc1_,virc2_' VIR_MK4M_ROOTS='S2=$roots' python3 '$C' --arm vircm '$M/mk4$tag'"
done
# row 909 (2026-12-08): RESULTS-11's SLang scoreboard, by the command RESULTS-11:45 records, at the arm's named sha f1c3d89e9 over
# base 73bd3ac0d (both resolve at github.com/jyh/metaprl). Line 45 elides SL6's six names; they are in the SL6 row's FINAL cell
# (RESULTS-11:32), in slot order. With them the sl6 stage reads vir_l1sl6 (34 rules, 73 steps) and unstaged 3, as RESULTS-11's SL8.
chk2 "$V/harness/metaprl-counts-slang.tsv" "VIR_SLANG_ROOT=l1s_induction VIR_SLANG_SL6=sl6_type_fwd,sl6_type_bwd,sl6_atom_fwd,sl6_atom_bwd,sl6_expr_fwd,sl6_expr_bwd python3 '$C' --arm slangm --base 73bd3ac0d --ext f1c3d89e9 '$M/vir-metaprl'"
# row 909 (2026-12-08): count.py arms named in the prose that this script does not run, and why each stays out.
# - mk2 (RESULTS-17's MK2 and MK3): it reads vir's time ledger, which is kept seat-side and transcribed from the arm's posts
#   (RESULTS-17's "How each figure was read"), so it is not in this tree. RESULTS-17 prints the times each ledger figure is
#   computed from, and a non-author read (O88, 2026-12-08) recomputed every one from them.
# - mk5, mk6 (DECLARATIONS-MK): MK5 and MK6 are UNREACHED in RESULTS-17, so no figure exists to re-derive.
# - v3 (PREDICTIONS-amend-13): W3's Lean figures were read by its L1 form, v3l1 (the counts-w3-*.tsv rows above).
# slangm (RESULTS-11) and vircm at S1 and at S2 (both readings) are checked above.
# Not a count file, so not checked here: harness/HEADLINES-L1L5.tsv is the input list of harness/headline_apps.py, which re-checks
# every pin against its declaration at each run and exits 2 on a stale one.
# row 46: the axiom gate over the compose audit and the clean-rebuild Lean audit. 2026-11-25 (row 429): both are TRIPLE receipts
# (build line + audit log + imported control; harness/axiom_gate.py), taken through the projects' logged-build.sh. Before this
# the two logs read here were the old PAIR (compose/logs/audit-008, lean/repro/audit-control-002, `--legacy-pair`); they stay
# in the tree as the record they were. Each receipt is named in full, so a newer log cannot silently replace it.
# km/'s (row 1036, 2026-12-21): 32 theorems of k5/, k7/, s3/ and deflate/ that s4's pages cite, over this tree's compiler.
for R in "compose/logs/audit-009.log --build compose/logs/build-025.log --control compose/logs/audit-control-001.log" \
         "lean/repro/audit-control-003.log --build lean/repro/build-triple-001.log" \
         "s3/logs/ne-022.log --build s3/logs/ne-020.log --control s3/logs/ne-021.log" \
         "k7/logs/ne-r-010.log --build k7/logs/ne-r-008.log --control k7/logs/ne-r-009.log" \
         "km/logs/km-004.log --build km/logs/km-002.log --control km/logs/km-003.log"; do
  set -- $R; A=$1; shift; args=""
  while [ $# -gt 0 ]; do args="$args $1 $V/$2"; shift 2; done
  n=$((n+1)); python3 "$V/harness/axiom_gate.py" "$V/$A" $args > "$M/ag.out" 2>&1; r=$?   # rc of the GATE, not of a pipe
  sed 's/^/  /' "$M/ag.out"; [ $r -eq 0 ] || fail=1
done
# row 445 (2026-11-25, RESULTS-16): OBJECT-NOCHECK-ENTRY's counts (NE8's print identity, NE1/NE2's statement reads, NE6's build
# lines, dF's instruction counts) re-derived from the committed logs and captures by harness/ne_counts.py. Its two triple
# receipts (s3 ne-020/021/022, k7 ne-r-008/009/010) are gated in the loop above.
chk2 "$V/harness/ne-counts.tsv" "python3 -I '$V/harness/ne_counts.py' '$V'"
# RESULTS-18 (2026-11-30): amend-29 MI1–MI6 re-derived from git objects at bba9714, and MI7 from the control's log, by
# harness/mi_counts.py (DECLARATIONS-S3 Addendum 32). MI6 reads x86lean at s3's pin from s3/.lake/packages/x86lean; a clone
# without it prints UNREADABLE and this check reads DIFF. The instrument's own selftest must read rc 0 beside it.
chk2 "$V/harness/mi-counts.txt" "python3 -I '$V/harness/mi_counts.py' all; python3 -I '$V/harness/mi_counts.py' mi7 '$V/s3/logs/bvc-001.log'"
n=$((n+1)); python3 -I "$V/harness/mi_counts.py" --selftest > "$M/mi-self.out" 2>&1; r=$?
grep -F 'selftest:' "$M/mi-self.out" | sed 's/^/  /'; [ $r -eq 0 ] || fail=1
# row 432 (2026-11-25): the triple's POPULATION, with no Lean run. harness/triple_drive.py --dry-run derives every lake project and
# audit from the tracked tree and refuses (rc 2) any project that could not issue a triple receipt (no wrapper, no AuditControl.lean,
# two in-file controls). No count is typed here: the script prints the population it found. The real drive (it builds) is
# `PRIO=P1 SEAT=<seat> python3 harness/triple_drive.py <scratch dir>`, opt-in and never run by this script.
n=$((n+1)); python3 -I "$V/harness/triple_drive.py" "$M/td" --dry-run > "$M/td.out" 2>&1; r=$?
grep -E '^(# population|TRIPLE-DRIVE)' "$M/td.out" | sed 's/^/  /'; [ $r -eq 0 ] || fail=1
echo "REPRODUCE files=$n rc=$fail (limit: extraction only; no rebuild, no verdict re-run; Q rows stay Q)"
exit $fail
