# RESULTS — STATUS-vir row 837: T's fourth rule, B4 `--live-load` (PREDICTIONS-T-LIVELOAD, pinned at 093929b1)

Scored 2026-12-06 by the 205th vir head on local branch `brownfield-layer`. Python + native only, 0 logs. **6 HOLD, LL6 PART:
its main run holds, its PINNED CONTROL did not fire** (mutant L2 touches only the int-slot branch; musl's live value is a
pointer). The gap behind it, closed post-pin and disclosed: A36's pinned fixtures never produced B4's POINTER branch.
**Both musl releases are now through T** (four opt-in rules, every layer mode), and each agrees with the native ASan binary on
all 611 census cases.

| id | verdict | measured |
|---|---|---|
| LL1 | **HOLDS** | A36 run on T's unchanged rules (98272681's translate): `1 arms failed`, `A36 raised TypeError("translate() got an unexpected keyword argument 'liveload'")` (probes/liveload/selftest_red.out). After B4: `0 arms failed` (selftest_green.out). |
| LL2 | **HOLDS** | A36 in A33's four modes: (a) ip under intphi refused `use of %7 with no value in this block`; (b) under intphi + liveload ip ACCEPTED, `info['liveload'] == [('7', 'a', 'cond.end10')]`, the 9 PINNED rows of dnrules.native.txt equal; (c) ip_st refused: `live-load: %7 (a load of %a in for.body) is read in cond.end10, and a store to %a may come between: store i32 7, ptr %a`. **Post-pin addition (LL6):** lp.c, the pointer branch (below). |
| LL3 | **HOLDS** | tools/t_liveload_mutants.py (probes/liveload/mutants.out): L0 identity 0 failing; **L1** (path check dropped) 4 failing checks, A36 only (ip_st accepted); **L2** (int binding = the zero placeholder) 28, A36 only, on values; **L3** (the defining block not excluded) 1, A36 only (ip refused: cond.end10's own store to a, reached back through for.body). |
| LL4 | **HOLDS** | t_unchanged T@98272681 vs the new T, flags off: `files 102, runs 6528 (old: 3104 accepted, 3424 rejected), differ 0` (102 = the pinned 100 + ip_st + the post-pin lp). The census (census_after.out), base flags ptreq + intphi, both modes: with vs without liveload the differing files are exactly dn_expand_fixed_a, dn_expand_fixed_a2, ip, ip_st, and the post-pin lp. In {layer, nodefault, capvar}: the route-(A) pair, ip and lp ACCEPTED, ip_st refused naming live-load; in {}: ip and lp ACCEPTED, ip_st refused naming live-load, the route-(A) pair refused at the bitwise `and`, as pinned. The old T's predictor over the 102 files (predict_after_lp.out) names lp in its set (`%2 from slot %p`), so the post-pin member was predicted by the pinned instrument. |
| LL5 | **HOLDS** | object-MUSL/run_t_837.out: **dn_expand_fixed.O0.ll (v1.1.2) ACCEPTED in exactly the 8 layer modes**, the 8 non-layer refused at `%and = and i32 %conv4, 192`; dn_expand.O0.ll 8 of 16 as at row 836. check_837_ll5.out: v1.1.2's binding `[('1', 'dest.addr', 'cond.end')]` (Lean text 72,401 bytes, sha256/16 c7cd393d92764ba6); v1.1.1's term, info, table and Lean text EQUAL with and without `--live-load` (49,001 bytes, b63b3568bdd49196). |
| LL6 | **PART: the main run HOLDS; the PINNED CONTROL is FALSE** | dn-t-agree-837.out (`--live-load`): **v1 0 disagreements (RET 594 · ASAN 4 · HANG 13), v2 0 disagreements (RET 611)**; the most steps of a finishing run 14,680 (v1), 15,864 (v2), fuel 400,000. The flagless tool on T@98272681 (the same sha256/16 ea564018…) reproduces row 836's v1 run line for line. **Pinned control:** v2 on L2's T, **0 disagreements** (dn-t-agree-837-mutantL2.out): L2 rewrites only the INT branch, musl's live value is a POINTER (dest's load). **Post-pin, disclosed:** **L5** (a ptr binding one cell past its offset) on v2: **18 disagreements** (T4, the 255-byte clamp boundary, accepted by T where native refuses, first), so the census does reach B4's binding; **L4** (a ptr binding's offset dropped to 0): 0 on v2, since dest's offset at cond.end IS 0, a fact no offset mutant can show on musl. lp.c (p at offset 1, its load read after a clamp's merge; 9 native rows by run_native_lp.py, ASan + UBSan) carries the pointer branch into A36: L4 and L5 each 36 failing checks, A36 only. |
| LL7 | **HOLDS** | 0 logs. Files that existed before the pin and changed: tools/llvm2s1.py, object-MUSL/dn_t_agree.py (the opt-in `--live-load`), object-MUSL/CMD.txt (a note), PRICE-MUSL-DNEXPAND.md (ADDENDUM 3, appended). Post-pin edits to files the pin created: tools/t_liveload_mutants.py gained L4, L5; probes/liveload/CMD.txt notes. Post-pin new files: lp.c, lp_native.c, run_native_lp.py, lp.O0.ll, lp.native.txt, object-MUSL/t_modes_837.py, check_837_ll5.py, the outputs. |

## The rule, in T (tools/llvm2s1.py)
`--live-load` (`liveload=`): for a value `%x = load T, ptr %s` (%s a promoted slot; a ptr slot neither nullable nor tagged) in
block X and read in block Y ≠ X (a phi's incoming operand excepted), Y's arm binds %x at its entry to the slot's state value
(an iN slot's value; a ptr slot's (region, its moving offset or 0)), when no store to %s lies after the load in X, nor in a block
on a path from X's successors to Y that avoids X, Y counted only when such a path returns to Y. Otherwise refused when Y is
built, naming live-load and the store. `info['liveload']` lists (value, slot, block).

## What this changes
- **PRICE-MUSL-DNEXPAND §4 step 1 is DONE**, at four rules, not three: `--one-region base:end,src --ptr-eq --int-phi --live-load`
  takes both releases (under D1) in every layer mode, and each term agrees with the native binary on the 611-case census:
  v1.1.1's overflow is a store fault at the native offset, its hang runs out of fuel; v1.1.2 returns what native returns.
- **Next (row 838): §4 step 3**, the S2B stages by the existing generators (statics, typed lift, CV0/CV), 6–10 logs (Lean).
- A method note, kept on a seat card: a fixture set chosen per RULE can still miss a BRANCH of
  the rule (int vs pointer slot); list each rule's branches against the fixtures before pinning the control.
