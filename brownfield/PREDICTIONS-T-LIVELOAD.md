# PREDICTIONS — STATUS-vir row 837: T's fourth rule for musl v1.1.2, B4 `--live-load` (a slot load live across blocks)

Pinned 2026-12-06 by the 205th vir head on local branch `brownfield-layer`, BEFORE any selftest arm or any change to
tools/llvm2s1.py (T at 98272681). Row 836's FINDING (RESULTS-T-DNRULES DR7): musl v1.1.2 is refused in all 16 modes at
`use of %1 with no value in this block`: `%1 = load ptr, ptr %dest.addr` in `entry`, read in `cond.end` after the clamp's phi.
ip.c's third phi has the same shape (`%7`, a's load in `for.body`, read in `cond.end10`). Python + native only, 0 logs.

## The change (the object): one opt-in flag (off by default: every other output unchanged)
- **B4 `liveload=True`, CLI `--live-load`.** T builds each block as its own dispatcher arm, so an SSA value read in a block
  other than its own is refused today. Under B4, such a value `%x` defined in block X by `%x = load T, ptr %s`, %s a promoted
  scalar slot (an iN slot, or a ptr slot that is neither nullable nor tagged), and read in block Y ≠ X, is BOUND at Y's entry to
  the slot's value in Y's entry STATE (the state already carries every promoted slot) — when no store to %s can lie between:
  (i) none after the load in X, and (ii) none in any block on a path from X's successors to Y that does not pass through X again
  (passing through X re-runs the load), Y itself counting only if such a path returns to Y. Otherwise REFUSED, naming live-load
  and the store. A phi's incoming operand is not a use in Y (it is read at the edge) and is unchanged. `info['liveload']` lists
  each binding (value, slot, block), named only when present. No header line: the binding is exact, not an assumption.
- object-MUSL/dn_t_agree.py gains `--live-load` (passes liveload=True); without it, its row-836 run reproduces byte for byte.

## Fixtures
- probes/dnrules/ip.O0.ll (pinned at row 836; its native rows in dnrules.native.txt, 9 rows, never re-derived).
- **probes/liveload/ip_st.O0.ll, the REFUSAL plant**, constructed by probes/liveload/mk_plant.py from ip.O0.ll: one line
  `store i32 7, ptr %a` in `cond.true8`, so %7 is stale at `cond.end10`'s entry on that path only. Constructed, not compiled:
  valid C cannot give clang -O0 this shape for a promoted slot (the read and the write would be unsequenced).
- object-MUSL/dn_expand_fixed.O0.ll (v1.1.2 under D1) and dn_expand.O0.ll (v1.1.1).

## Predictions
| id | prediction |
|---|---|
| LL1 | **RED first:** arm A36 added to the selftest and run on T's unchanged rules (98272681's translate): `1 arms failed`, `A36 raised TypeError(…'liveload'…)`; every other arm passes. After B4: `0 arms failed`. |
| LL2 | **A36**, in A33's four modes: (a) under intphi without liveload, ip refused `use of %7 with no value in this block`; (b) under intphi + liveload ip ACCEPTED, `info['liveload']` = [('7', 'a', 'cond.end10')], and the 9 PINNED native rows of dnrules.native.txt equal; (c) ip_st under intphi + liveload REFUSED, the message naming live-load and the slot `a`. A35 keeps its ip1 values; its ip-refused-at-%7 check stays (it runs without liveload). |
| LL3 | **Mutants** (tools/t_liveload_mutants.py, row 817's mirror form): L0 identity, 0 failing; **L1** (the path check dropped: every slot load binds) red at **A36 only**; **L2** (the binding is the slot's zero placeholder, not the entry state's value) red at **A36 only**, on values; **L3** (the defining block not excluded: paths through X count) red at **A36 only** (ip refused, since cond.end10 stores a and loops back through X). |
| LL4 | **Nothing else moves.** t_unchanged T@98272681 vs the new T (flags off): **files 101, differ 0** (100 + ip_st). The census (tools/t_liveload_census.py, modes {} and {layer, nodefault, capvar}, base flags ptreq + intphi; its `--predict` on T@98272681 is pinned: probes/liveload/predict_before.out): with vs without liveload the differing files are **exactly** `object-MUSL/dn_expand_fixed_a.O0.ll, object-MUSL/dn_expand_fixed_a2.O0.ll, probes/dnrules/ip.O0.ll, probes/liveload/ip_st.O0.ll`, in both modes: in {layer, nodefault, capvar} the first three ACCEPTED and ip_st refused naming live-load; in {} ip ACCEPTED, ip_st refused naming live-load, the two route-(A) files refused at the bitwise `and`. |
| LL5 | **musl.** With `--one-region base:end,src --ptr-eq --int-phi --live-load`, T in its 16 default modes: **dn_expand_fixed.O0.ll (v1.1.2) ACCEPTED in exactly the 8 layer modes**, the 8 non-layer refused at `%and = and i32`; its `info['liveload']` names `%1` from `dest.addr`, bound in `cond.end`. dn_expand.O0.ll (v1.1.1): 8 of 16 as at row 836, its term and Lean text byte-identical with and without `--live-load` (it reads no live value). |
| LL6 | **v1.1.2 against the native census** (object-MUSL/dn_t_agree.py --live-load, mode {layer, nodefault, capvar}, the 611 cases): **v2 0 disagreements, RET 611**; v1 under --live-load again 0 (RET 594 · ASAN 4 · HANG 13). Control: the same v2 run on mutant L2's T disagrees on at least one case. |
| LL7 | Budget: 0 logs. Pre-existing files changed: tools/llvm2s1.py and object-MUSL/dn_t_agree.py (the flag), plus notes. |

## What would show this file wrong
A36 green on the unchanged T; a pinned native row the term misses; a surviving mutant or one red outside A36; a t_unchanged
difference; a census difference outside the four files or a different outcome than LL4 says; v1.1.2 refused in a layer mode (a
fifth construct) or its census disagreeing on any case (B4 binds a wrong value somewhere the fixtures do not reach); musl's live
value turning out not to be a slot load (then a state slot per live SSA value, priced first).
