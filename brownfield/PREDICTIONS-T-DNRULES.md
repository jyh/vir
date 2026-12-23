# PREDICTIONS — STATUS-vir row 836: T's three rules for musl `__dn_expand` (B1 one region, B2 pointer equality, B3 integer phi)

Pinned 2026-12-06 by the 205th vir head on local branch `brownfield-layer`, BEFORE any selftest arm or any change to
tools/llvm2s1.py (T at 90e43f50). The rules are PRICE-MUSL-DNEXPAND §2's, route (B) as decided at row 834 (posted with both arms;
no word reversed it). Python + native only, 0 logs.

## The change (the object): three opt-in flags, rows 786–788 and 816–817's form (off by default: every other output unchanged)
- **B1 `oneregion='BASE:P1,P2,…'`, CLI `--one-region BASE:P1,P2`.** The named pointer parameters P1, P2 point INTO BASE's
  region: each is NOT a region (no cap), and enters as (BASE's cap, ARG_Pi), ARG_Pi an Int OFFSET argument carried in the state
  (a new layout kind, last in the layout). A ptr slot that receives `store ptr %Pi` holds BASE's region at that offset (a slot
  with an offset component, as a moving slot's). **Caller's contract, DECLARED and not checked by T** (as C2's non-null
  assumption is): 0 ≤ ARG_Pi ≤ BASE's length (C's one-past-the-end rule); any order between them the function needs (dn_expand's
  src ≤ end) is the triple's. `info['oneregion']` = {'base': BASE, 'shared': [P1, …]}; the Lean header carries a ONE-REGION line.
  A declaration naming no pointer parameter, BASE itself as shared, or a repeated name is REFUSED, naming one-region.
  **No l2 edit:** the term is an ordinary S1 term over one more Int state component; the contract is a precondition a triple
  states (so this pin does not fire the price's WRONG IF for route (B)).
- **B2 `ptreq=True`, CLI `--ptr-eq`.** `icmp eq|ne ptr %a, %b` of two region pointers in ONE region is the equality of their
  offsets (a bool, in every mode). Across two regions: REFUSED ("two regions"), as the difference already is (C5). A formed
  pointer escaping by such a compare is probed under movechk_formed, as its null compare is (row 737). Null compares keep C2.
- **B3 `intphi=True`, CLI `--int-phi`.** An `iN` phi (N = 8, 16, 32, 64) is a state slot exactly as row 516's `i1` phi:
  written by each incoming edge's jump from that predecessor's operand; its initial value `bits N 0` in layer mode (the state
  keeps one type, D1), `int 0` otherwise. `i1` phis are unchanged.

## Fixtures (probes/dnrules/, probes/sudo/CMD.txt's O0 command by build_ll.sh; 0 home paths) and the unchanged T on them
Measured on T at 90e43f50 by probes/dnrules/run_t.sh (t_modes, 16 modes; site by object-MUSL/t_site.py):
| fixture | what it exercises | unchanged T, 16 modes | site |
|---|---|---|---|
| or1.c | base, end, src into one object; p = src, p = base + (c − 128), p + 1 (B1 only) | 0 accepted | :583 "ptr slot p holds two regions" (dn_expand's site) |
| pe.c | `p != e`, `p == b + k` within one region (B2 only) | 0 | :693 "a pointer used as a value" at `icmp ne ptr` |
| pe2.c | `a == b`, two pointer parameters (B2's refusal) | 0 | :693, at `icmp eq ptr` |
| ip.c | three i32 phis: a constant/loaded clamp, two computed values, one in a loop (B3 only) | 0 | :1186 "outside the first subset: %cond = phi i32" |
The native oracle: probes/dnrules/dnrules_native.c with the three fixtures under ASan + signed-overflow UBSan (-O0, no recovery),
run by run_native.py on cases.txt → dnrules.native.txt, **31 rows (or1 14, pe 8, ip 9), each `RET r`, every run clean**.
Expected values in the arms are read from that file, never typed.

## Predictions
| id | prediction |
|---|---|
| DR1 | **RED first:** arms A33 (B1), A34 (B2), A35 (B3) are added to T's selftest and run on T at 90e43f50 before the rules: `3 arms failed`, each `A3x raised TypeError(…unexpected keyword argument…)`; every other arm passes. After the rules: `0 arms failed`. |
| DR2 | **A33 (B1):** (a) without the flag or1 is refused "ptr slot p holds two regions"; (b) with `oneregion='base:end,src'` in modes {}, {layer}, {layer, nodefault, capvar}, and the last with movechk_join, poison_join, movechk_formed: ACCEPTED, `info['oneregion']` as declared, no cap for end or src in the layout, the Lean text names ONE-REGION, and on all 14 native rows the term returns the native value; (c) `base:end,nosuch`, `base:base,end` and `nosuch:end` are each refused naming one-region. |
| DR3 | **A34 (B2):** (a) without the flag pe and pe2 are refused "a pointer used as a value"; (b) with `ptreq` in the four modes above pe is ACCEPTED and returns the native value on all 8 rows; (c) pe2 with `ptreq` is refused, the message naming two regions. |
| DR4 | **A35 (B3):** (a) without the flag ip is refused "outside the first subset: %cond = phi i32"; (b) with `intphi` in the four modes ip is ACCEPTED, its layout holds the three phi slots, and it returns the native value on all 9 rows. |
| DR5 | **Mutants** (tools/t_dnrules_mutants.py, a symlinked mirror per mutant, row 817's form): D0 the identity, 0 failing; **D1** (B1: a shared parameter's offset enters as 0) red at **A33 only**; **D2** (B2: the cross-region refusal dropped) red at **A34 only**; **D3** (B2: `ne` read as `eq`) red at **A34 only**; **D4** (B3: an integer phi takes its FIRST incoming value whatever the edge) red at **A35 only**. |
| DR6 | **Nothing else moves.** tools/t_unchanged.py T@90e43f50 vs the new T (2^6 modes, the three flags off): **files 99, differ 0**. Its control: `--new-kw ptreq=True` differs, on exactly the 3 files below; `--new-kw intphi=True` likewise on its 3. The census (tools/t_dnrules_census.py, modes {} and {layer, nodefault, capvar}; its `--predict` run on T at 90e43f50 is pinned here): with vs without **ptreq** the differing files are exactly `object-MUSL/dn_expand_a.O0.ll, probes/dnrules/pe.O0.ll, probes/dnrules/pe2.O0.ll`; with vs without **intphi** exactly `object-MUSL/dn_expand_fixed_a.O0.ll, object-MUSL/dn_expand_fixed_a2.O0.ll, probes/dnrules/ip.O0.ll` (the files the unchanged T refuses AT the construct, in both modes; the three -O1 files with iN phis are refused earlier and must not move). |
| DR7 | **The musl files themselves.** With `--one-region base:end,src --ptr-eq --int-phi`, T on object-MUSL/dn_expand.O0.ll (v1.1.1 under D1) and dn_expand_fixed.O0.ll (v1.1.2 under D1) in its 16 default modes: **ACCEPTED in exactly the 8 layer modes, each file**; the 8 non-layer modes refused at the bitwise `and` (`%and = and i32`), as the stand-ins were (PRICE §1). No fourth refusal (the price's WRONG IF item 2). |
| DR8 | **T's musl terms against the native census** (object-MUSL/dn_t_agree.py, new): mode {layer, nodefault, capvar} with the three flags, the census's 611 cases (TARGETED 11 + POPULATION 600, seed 834; dn_census.py's list and its native runner, imported, not copied), each version: every native `RET r` with its dest bytes equals T's return and DEST cells; every native `ASAN … WRITE DEST+o` is T stuck at a store into DEST at offset o; every native HANG is T out of fuel (fuel 400,000; the most steps any finishing run took is printed beside it). **0 disagreements; v1 RET 594 · ASAN 4 · HANG 13; v2 RET 611.** Its control: the same run on mutant D1's T disagrees on at least one case. |
| DR9 | Budget: 0 logs. Pre-existing files changed: tools/llvm2s1.py only (plus object-MUSL/CMD.txt notes). |

## What would show this file wrong
A33–A35 green on the unchanged T; a native row where a term's value differs; a surviving mutant, or one red outside its arm; any
t_unchanged difference with the flags off; a census difference outside the six named files; a musl file refused in a layer mode
(a fourth rule), or accepted in a non-layer mode; a disagreement in DR8 (a mistranslation by T's own rules, which the stand-ins
could not show); B1 needing anything but T's Python (an l2 edit routes to (A), the deviation declared in every result).
