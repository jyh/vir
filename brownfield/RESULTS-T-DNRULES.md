# RESULTS — STATUS-vir row 836: T's three rules for musl `__dn_expand` (PREDICTIONS-T-DNRULES, pinned at 19579de4)

Scored 2026-12-06 by the 205th vir head on local branch `brownfield-layer`. Python + native only, 0 logs. **6 HOLD (DR5 with a
post-pin mutant, DR9 with a disclosure), DR4 FALSE AS PINNED on one of its three phis, DR7 HALF FALSE, DR8 PART (v1 only).**
**FINDING: musl v1.1.2 needs a FOURTH T rule** (an SSA value live across blocks, at the clamp's ternary). The price page's
"What would show this page wrong" item 2 FIRED: its B3 stand-in rewrote the ternary as a statement, which hid it.

| id | verdict | measured |
|---|---|---|
| DR1 | **HOLDS** | A33–A35 written into the selftest and run on T's unchanged rules (90e43f50's translate): `3 arms failed`, the three lines `A3x raised TypeError("translate() got an unexpected keyword argument '<flag>'")` (probes/dnrules/selftest_red.out). After the rules: `0 arms failed`, rc 0 (selftest_green.out). A35 was amended after the pin (DR4). |
| DR2 | **HOLDS** | A33 green in {}, {layer}, {layer, nodefault, capvar} and the last with the hardened three: without the flag or1 refused "ptr slot p holds two regions"; `base:end,nosuch`, `base:base,end`, `nosuch:end` each refused naming one-region; with `oneregion='base:end,src'` ACCEPTED, info `{'base': 'base', 'shared': ['end', 'src']}`, no cap for end or src, the ONE-REGION header line, and the 14 native rows equal in every mode. |
| DR3 | **HOLDS** | A34 green in the four modes: without the flag pe and pe2 refused "a pointer used as a value"; pe2 under ptreq refused, "pointer equality across two regions"; pe under ptreq ACCEPTED, 8 of 8 native rows. |
| DR4 | **FALSE AS PINNED (one phi of three); B3 HOLDS on a post-pin fixture** | ip under intphi is REFUSED in every mode: `use of %7 with no value in this block (an SSA value live across blocks is outside the subset)`. `%7` is `a`'s load in `for.body`, added in `cond.end10` to the third phi (`a + (i == 1 ? e : d)` loads a BEFORE the ternary's blocks): a construct the pin did not read. **Post-pin, disclosed:** ip1.c is ip.c with the loop's ternary stored first (`x = i == 1 ? e : d; a = a + x;`); its native table ip1.native.txt comes from the UNCHANGED dnrules_native.c built with ip1.c (run_native_ip1.py; 9 rows, equal to ip's). Under intphi ip1 is ACCEPTED in the four modes, its three phi slots in the layout, 9 of 9 rows. A35 now checks ip refused AT `%7` (the boundary is in the arm) and the values on ip1; the pinned .ll files are byte-identical after build_ll.sh gained ip1 (cmp). |
| DR5 | **HOLDS, one mutant added post-pin** | tools/t_dnrules_mutants.py (probes/dnrules/mutants.out): D0 identity rc 0, 0 failing; **D1** (offset → 0) 44 failing checks, A33 only; **D2** (cross-region refusal dropped) 4, A34 only; **D3** (`ne` read as `eq`) 32, A34 only; **D4** (first incoming value) 2, A35 only, BUT by a raise (`use of %sub`: the first edge's operand is unbound on the other edge), so A35's value checks never ran under it. **D4b (post-pin):** an integer phi's slot not written by its edge: 32 failing checks, A35 only, on values (8 of 9 rows × 4 modes; the row 0 0 agrees). |
| DR6 | **HOLDS** | t_unchanged T@90e43f50 vs the new T, flags off: `files 100, runs 6400 (old: 3104 accepted, 3296 rejected), differ 0` (100 = the pinned 99 + ip1). Controls: `--new-kw ptreq=True` differ 192 on exactly dn_expand_a, pe, pe2; `--new-kw intphi=True` differ 256 on dn_expand_fixed_a, dn_expand_fixed_a2, ip, and ip1. The census (census_after.out), both modes: the same 3 and 3 + ip1. The old T's own predictor over the 100 files (predict_after_ip1.out) puts ip1 in the intphi set, so the post-pin member was predicted by the pinned instrument, not by me. The three -O1 files with iN phis did not move. |
| DR7 | **HALF FALSE** | object-MUSL/run_t_836.out. **dn_expand.O0.ll (v1.1.1): ACCEPTED in exactly the 8 layer modes**; the 8 non-layer modes refused at `%and = and i32 %conv, 192`, as pinned. **dn_expand_fixed.O0.ll (v1.1.2): 0 of 16**, every mode `use of %1 with no value in this block (an SSA value live across blocks is outside the subset)`. `%1 = load ptr, ptr %dest.addr` sits in `entry`, before the clamp's branch; `cond.end` forms `dend = dest + phi` from it. The B3 stand-in (dn_expand_fixed_a3.c) clamped `room` in its own statements, so its dest was loaded after the merge. |
| DR8 | **PART: v1 HOLDS; v2 NOT RUN (DR7)** | object-MUSL/dn_t_agree.py (dn_census.py's cases and native runner imported): **v1, 611 cases, 0 disagreements; RET 594 · ASAN 4 · HANG 13**, as pinned. Each native overflow is T stuck at a store into DEST at the same offset (T1 +4, P051 +6, P259 +2, P522 +3); each native hang is T out of fuel; the most steps of a finishing run 14,680 (fuel 400,000). Control (dn-t-agree-v1-mutantD1.out): the same run on D1's T, **93 disagreements**, rc 1. v2 owes its half to row 837. |
| DR9 | **HOLDS, disclosed** | 0 logs. Files that existed before the pin and changed: tools/llvm2s1.py, plus object-MUSL/CMD.txt (a note) and, NOT named in the pin, PRICE-MUSL-DNEXPAND.md (ADDENDUM 2, appended; no earlier line edited). Post-pin edits to a file the pin created: probes/dnrules/build_ll.sh (ip1 added). Post-pin new files: ip1.c, ip1.O0.ll, ip1.native.txt, run_native_ip1.py; the tools t_dnrules_mutants.py, object-MUSL/dn_t_agree.py, t_modes_836.py; the outputs. |

## What the rules are, in T (tools/llvm2s1.py)
- `--one-region BASE:P1,P2` (`oneregion=`): the Pi are not regions; each enters as (BASE's cap, ARG_Pi), an Int offset in a new
  layout kind `poff`, last; a slot storing %Pi holds BASE's region at that offset (a moving slot's form). The caller's contract
  0 ≤ ARG_Pi ≤ BASE's length is ASSUMED, in the info and the Lean header (ONE-REGION), as C2's non-null is. No l2 edit: the S1
  term only gains Int state components, so route (B) stands.
- `--ptr-eq` (`ptreq=`): `icmp eq|ne ptr %a, %b`, both region pointers in one region → `eq` of the offsets (or its `not`);
  across two regions refused; a formed operand is probed under movechk_formed (row 737's escape list gains the compare).
- `--int-phi` (`intphi=`): an iN phi is a slot as row 516's i1 phi, its incoming value at its width (`lop` in layer mode), its
  initial value `bits N 0` (layer) or `int 0`.

## FINDING and what it changes
- **A fourth rule for v1.1.2: an SSA value live across blocks.** clang -O0 evaluates `dest` before the ternary's branch and keeps
  it in a register through the diamond. T builds each block as its own dispatcher arm, so a value crossing an edge must ride in
  the state. The two shapes met (`%1`, a ptr slot's load; `%7`, an int slot's load) are both LOADS FROM A PROMOTED SLOT with no
  store to that slot between the load and the use, so the value equals the slot's at the use block's entry, which the state
  already carries. **Row 837 (next): B4, a slot load live across blocks is re-read from the state at the use block's entry, when
  no store to that slot lies on any path from the load to that entry; anything else stays refused.** Pin first; the red arm is
  ip.c (its pinned native rows) and dn_expand_fixed itself; then DR7's v1.1.2 half and DR8's v2 half.
- **v1.1.1 is through T today** (three rules, every layer mode) and agrees with the native binary on all 611 census cases,
  faults and hangs included. The overflow is a store fault at the native offset, in T's own term.
- PRICE-MUSL-DNEXPAND §2's "three rules" is three for v1.1.1 and four for v1.1.2 (its ADDENDUM 2).
