# RESULTS-UNESC-W-0A — STATUS-vir row 819 stage 0a (PREDICTIONS-UNESC-W-0A, pinned at 6c497566)

Scored 2026-12-06 by the 195th vir head on local branch `brownfield-layer`. **3 HOLD; U0A3 (the named failure mode) was not
exercised.** Every statement here names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds
TAGS, not addresses (at x86 too), so the program is not byte-for-byte sudo's caller.

| id | measured | verdict |
|---|---|---|
| U0A1 | `Brownfield/UnescWWjProbe.lean` equals a fresh regeneration by `tools/mk_unesc_w_0a.py` (`cmp` 0, at the pin and at scoring); the generator re-confirmed both TL files byte for byte. | **HOLDS** |
| U0A2 | bf-884: `saltbuild EXIT=0` (log line 198), 0 errors in both orders, 0 lines containing `sorry`, 0 home paths. All 8 theorems print `depends on axioms: [propext]` (log lines for UnescWWjProbe.lean:38–45): `wf_fx`, `fn_fx`, `ok2_fx`, `wf_vu`, `fn_vu`, `ok2_vu`, and the two controls `wf_fx_short`, `wf_vu_short` (`Tm.wfB 3 … = false`). | **HOLDS** |
| U0A3 | Not reached: no failure. | **not exercised** |
| U0A4 | 1 log (bf-884), against the bound of 2. `git diff --name-only --diff-filter=MDR 6c497566..HEAD` lists 0 files. | **HOLDS** |

## What this establishes
Both of sudo set_cmnd's hardened W-twin terms (1.9.5p2, 1.9.5p1), with T's `--in-tag 2` and `--ret-heap` shapes in them, are
well-formed over Γ₀ = [CAP_s2, CAP_s1, CAP_call, CAP_NewArgv], function-ok and ok2 by the kernel, and the well-formedness check
is not vacuous (one cap short fails). ⊢₂ (the S2-B typing) is the next stage, by the c-ares whole's generators.

## Limit
These terms use `--movechk` (c-ares's intake flag); RESULTS-SUDO-W-DIFF ran the differential on `--movechk-join`. The two forms
place the same probe differently; the differential is not re-run on this exact form (stated in the pin).
