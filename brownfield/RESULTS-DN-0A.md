# RESULTS-DN-0A — STATUS-vir row 838 stage 0a (PREDICTIONS-DN-0A, pinned at c5b7e764)

Scored 2026-12-06 by the 206th vir head on local branch `brownfield-layer`. **3 HOLD; DN0A3 (the named failure mode) was not
exercised.** Every statement here names B1's ASSUMED contract: under `--one-region base:end,src` the parameters `end` and `src`
point INTO base's region and enter as Int offsets, and the caller guarantees 0 ≤ each offset ≤ base's length; T checks none of
it. Both terms are musl's text under D1.

| id | measured | verdict |
|---|---|---|
| DN0A1 | `Brownfield/DnExpandJProbe.lean` equals a fresh regeneration by `tools/mk_dn_0a.py` (`cmp` 0, at the pin and at scoring); the generator re-confirmed both TL files byte for byte. | **HOLDS** |
| DN0A2 | bf-941: `saltbuild EXIT=0` (log line 198), 0 errors in both orders (the first needle reads 1 on bf-931, a red log: the control), 0 lines containing `sorry`, 0 home paths. The log builds both TL modules and the probe (3 `Built` lines). All 8 theorems print `depends on axioms: [propext]` (log lines 189–196, for DnExpandJProbe.lean:39–46): `wf_v1`, `fn_v1`, `ok2_v1`, `wf_v2`, `fn_v2`, `ok2_v2`, and the two controls `wf_v1_short`, `wf_v2_short` (`Tm.wfB 1 … = false`). | **HOLDS** |
| DN0A3 | Not reached: no failure. | **not exercised** |
| DN0A4 | 1 log (bf-941), against the bound of 2. `git diff --name-only --diff-filter=MDR c5b7e764..HEAD` lists 0 files. | **HOLDS** |

## What this establishes
Both of musl `__dn_expand`'s hardened terms (v1.1.1, CVE-2014-3484; v1.1.2, the fix), with rows 836–837's four rules in them
(one region for base, end and src; pointer equality as offset equality; an integer phi; a slot load live across blocks), are
well-formed over Γ₀ = [CAP_dest, CAP_base], function-ok and ok2 by the kernel at the census case T7 (end 5, src 3, space 10), and
the well-formedness check is not vacuous (one cap short fails). It is the first time any of B1–B4's output has been elaborated.
Before the pin the same hardened terms agreed with the native ASan binary on all 611 census cases (0 and 0 disagreements), a
check that can fail on the hardened axis (control M1: 458). ⊢₂ (the S2-B typing) is the next stage, by the c-ares whole's
generators.

## Limits
- One instance (T7). `wfB`, `fnOk` and `ok2` are compile_x86's source-side tests that do not depend on typing; they say nothing
  about ⊢₂, safety or value.
- The instance meets B1's contract; the theorems do not state it (the contract binds the caller's state, which a closed term
  does not mention). It enters the triples' preconditions at L2.
- dn-t-agree-837.out names a T sha256/16 (c45db7f9…) that a7c13268 does not carry. Its outcome lines reproduce on the committed
  T (PREDICTIONS-DN-0A, pre-pin); the log itself is left as committed.
