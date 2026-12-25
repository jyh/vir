# STATUS-vir row 568: the S2-B probe — results against PREDICTIONS-S2B-PROBE (ab1d1eb)

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`. The order:
- SURVEY-S2B-TYPING (f6318d2), which names this probe;
- the predictions ab1d1eb;
- the generator and its three outputs, plus TypingBCheck.lean, committed before any build (72e1fbd);
- bf-204: Sim2B built; ONE error, in the check file (6803207, fixed);
- bf-205 GREEN.

**S2's simulation step re-runs, by renames alone, over a typing that admits capabilities in atoms, tuples and λ/fix types.**
TypingB is Typing2 with `hasCap` read as false, `Mask.empty` and `Mask.only` as `True`, and `Split` given a `both` case that shares a
capability. Every constructor's arity is kept. Sim2B is Sim2 under three judgement renames and one theorem rename. Its
`VIRC.sim2_step` builds on `[propext, Classical.choice, Quot.sound]`, with 0 proof edits. SURVEY §2's hypothesis holds for Sim2:
the simulation destructures the typing, but uses no cap-freeness, mask or ownership fact.

## Scored
| id | measured | verdict |
|---|---|---|
| SP1 | The generator's printed counts show every listed rename and all four definition swaps firing. With the renames undone, the files differ from their sources as follows. **Sim2B differs from Sim2 in exactly 6 lines:** 3 header lines, 1 import, and the blank line and axioms line at the end. **TypingB differs from Typing2 in its header and exactly the three definitions plus `both`.** InferB is Infer's soundness block alone. Two first runs REFUSED on my own rename lists, and in each case the list, not the source, was fixed: the soundness block names no `HasTypeL₂`, and Sim2 calls no `inferT_sound`. The census figure "5" was a count of the two names together. Each partial output was untracked and deleted before the next run. | **HOLDS** |
| SP2 | Sim2B (1,129 lines) built in bf-204 with 0 errors, and was replayed unchanged in bf-205: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. **`VIRC.sim2_step`: `[propext, Classical.choice, Quot.sound]`. 0 proof edits.** Sim2B prints 5 linter warnings. They are not errors, and the probe changes no tactic, so they are Sim2's own. | **HOLDS** |
| SP3 | `capvar_B : HasTypeAB [tcap] (.var 0) tcap` is on `[propext]`. `capvar_not2 : ¬ HasTypeA₂ [tcap] (.var 0) tcap` is on `[propext]` in bf-205; in bf-204 it carried `sorryAx` because of the missing import. The weakening binds: TypingB admits the atom that ⊢₂ refuses. | **HOLDS** |
| SP4 | **2 builds**, against ≤ 3. bf-204's one error was in the hand-written check file (a missing `import VIRL2.Typing2`). | **HOLDS** |

## What it means for SURVEY §4's price
- Part (i) is a mechanical copy so far. Sim2, the largest of the five S2 files at 71 KB, needed 0 edits. S2.lean, NoOvf.lean and
  NoOvfSrc.lean are the rest of (i), by the same generator.
- Parts (ii) (a checker, or T's annotations, for crc32's 16 KB body) and (iii) (S3's entry and driver for n caps and a non-cap
  result) are untouched by this probe.

## Limits
- One file of S2's five was re-run. S2's end-to-end refinement (`s2_refines`, `s2_init`) lives in S2.lean and NoOvf.lean, and is not
  re-run here.
- Sim2B stays in namespace VIRC, so it cannot be imported beside Sim2. Later rows that import both will need a namespace, and that is
  where a rename-only copy could first need an edit.
- A green proof under a weaker typing shows that the proof never used the weakened facts. It does not show that the compiled code
  is right for a term ⊢₂ refuses: that is exactly what sim2_step over HasTypeB states, and only for one step.
