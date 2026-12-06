# RESULTS — STATUS-vir row 792 stage 0a: the HARDENED whole-function term elaborates and meets the source-side tests (PREDICTIONS-CARES-WHOLE-0A, pinned a426691)

Scored by the 185th vir head on local branch `brownfield-layer`. The order: the pin with its generator and probe (a426691), then
bf-699, one build, at the first try.

**The 323,692-byte term of the whole of c-ares `ares_create_query` 1.12.0 elaborates in Lean.** That is T's hardened intake, 5.7×
the largest TL file built before it. At the acceptance's instance it passes compile_x86's three source-side tests by the kernel:
`Tm.wfB 4`, `Tm.fnOk` and `Tm.ok2`. The control `Tm.wfB 3` is false, so the `true` is not vacuous.

| id | measured | verdict |
|---|---|---|
| W0A1 | `Brownfield/CaresWholeWjProbe.lean` equals a fresh regeneration by `tools/mk_cares_whole_0a.py` (`cmp` 0, at the pin and at scoring). | **HOLDS** |
| W0A2 | bf-699: `saltbuild EXIT=0`, 0 errors in both orders, 0 lines containing `error` or `sorry`. `wf_wj`, `fn_wj`, `ok2_wj` and `wf_wj_short` each print `depends on axioms: [propext]` (log lines 188–191), the templates' line. | **HOLDS** |
| W0A3 | Not reached: no failure. | **not exercised** |
| W0A4 | 1 log, against the bound of 2. `git diff --name-only --diff-filter=MDR a426691..HEAD` lists 0 files. | **HOLDS** |

**3 HOLD; W0A3 (the named failure mode) was not exercised.**

- **The measurement this stage was for:** the build took 61.5 s, from the header's start stamp to its end stamp, queue
  included. The size of T's term is not a wall for elaboration or for the kernel's source-side checks.
- **What 0a does not cover:** ⊢₂ (typing, stage 1); the value (0b, priced next from this result); and the plain term
  (TL_cares_whole_cv), which is priced (PRICE-CARES-WHOLE-LEAN) and not elaborated.
