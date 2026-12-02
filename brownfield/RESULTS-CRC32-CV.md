# STATUS-vir row 565: zlib crc32_z's SAFETY over T's `--cap-var` term, closed — results against PREDICTIONS-CRC32-CV (06ea30e)

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`. The predictions were pinned by the 125th head before
the box-1 reboot. The order:
- the predictions 06ea30e;
- GreenCrc32Cv.lean and tools/splice_entry_cv.py committed before any build (5ed34cc);
- bf-200 RED on two defects in the new declarations, recorded with the fix (8f4281b), then bf-201 GREEN (cf7187b);
- CC4 pinned after the green and before its run (b8ad60d), then bf-202.

**`Brownfield.CVS.crc32_cv_safe` is GREEN** (bf-201: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, 18 s), on
`[propext, Classical.choice, Quot.sound]`. It is row 557's `crc32_safe` statement, over T's `--cap-var` term closed by the two caps
instead of T's default term: hlen alone, with no hypothesis on any cell's value. The closed instance is
`eCv' crc b len g := ((raiseT (tl_crc32_cv crc len)).subst 0 (.const (.cap g))).subst 0 (.const (.cap b))`. Γ₀'s index 0
(CAP_crc_table) is closed by g, and then index 1 (CAP_buf) by b.

## Scored
| id | measured | verdict |
|---|---|---|
| CC1 | `eCv'_eq` holds by `rfl`, on `[propext]` (bf-201). Its right-hand side is the entry with the fix atom folded as `FatCv` and `.cap b`, `.cap g` in the state's two cap slots. tools/splice_entry_cv.py spliced it, never by hand. That tool runs splice_entry.py unchanged and then closes Γ₀ in the order the term's own header gives. The line was put in by a script and diffed back equal. A second axis: the spliced text is byte-equal (456 B) to row 555's eCrcV1_eq right-hand side with FatC→FatCv and t→g. The tool's refusal controls: a missing Γ₀ mapping gives rc 2, and a term with no CAP-VAR header gives rc 2. | **HOLDS** |
| CC2 | GREEN on the three axioms. The diff 06ea30e..HEAD **only adds files**, so **0 library lines and 0 new rules**. GreenCrc32's block lemmas (c0, c3, c6, c8, c9) are re-proved as v0, v3, v6, v8, v9 over `FatCv`, with the SAME tactic text: 54 lines, `diff` rc 0 after the five renames [NOTE, READ-565-567 N1: this names no span; the non-author count reads 60, 57 or 48 lines by span and needs six patterns, each firing. Its re-derivation: same tactic text, 4 docstring lines differ after renames (control 30)]. The control is the same diff without the renames, which differs on 26 lines. They reuse its stepper `vrunC`, its state `sC`, its `PostC` and its default `cRet`; the default is equal to the cap-var chain's default by `rfl`. Every inserted `letE (ret <projection>)` on the proof's path was taken by `letRet_rule`. That is vstep's first alternative and its only rule for a letE, so a letE it could not take would have stopped `vrunC` and left a goal open. (The 18 is TC3's count over the whole term. Which of the 18 lie on the path was not counted.) The block lemmas were already green in bf-200 (v3 on the three axioms) while both of that build's defects sat in the two later declarations. | **HOLDS** |
| CC3 | GreenCrc32Cv.lean is **133 lines** (132 written, 1 spliced), against ≤ 200. It took **2 builds to green** (bf-200 red, bf-201 green), or 3 with CC4's red, against ≤ 6. All were `ticket P2` on committed sources. Beside the proof are two tools: splice_entry_cv.py (90 lines) and mk_crc32cv_reds.py (34 lines). | **HOLDS** |
| CC4 | Pinned at b8ad60d: ONE error at :127:63. bf-202 (`saltbuild EXIT=1`) gave **ONE error, at :127:63**, "omega could not prove the goal": the `by omega` for v0's `len ≤ Lb`. `CVSB.v3` and `CVSB.eCv'_eq` print the same axioms as the green, and `CVSB.crc32_cv_safe` alone carries `sorryAx`. The count, line and column were as pinned. | **HOLDS** |
| CC5 | The value is not in this row. It is STATUS row 567, in the shape of rows 556 and 561. | **HOLDS (by scope)** |

## What happened
- **bf-200 was red on two defects in the new declarations, not in the proof.**
  1. `eCv'`'s `.const (.cap g)` needed an `Atom₂` ascription. The expected type was `Sig.C ?m`, so `.cap` could not
     be resolved (a known shape: a generic atom must be named `Atom₂`). `eCv'` therefore held a `sorry`, and eCv'_eq's two rfl errors (:118, :119) are downstream
     of it.
  2. A docstring placed before `set_option … in` is a parse error (:116), so the maxRecDepth option did not bind.

  Both were fixed in one commit, with the red's log beside it. Neither was predicted. Both count toward CC3's budget.
- **The stepper needed nothing new.** CC2's claim was that `letRet_rule` takes each inserted letE. bf-200 answered it before the green:
  the block lemmas were green while the entry was still red.

## Limits
- `maxRecDepth 200000` on eCv'_eq was carried from the family (RefuteCrc32MC's `lift_mcj` rfl over T's term needed it at bf-196). Whether the `rfl`
  needs it was not measured.
- The statement is over the CLOSED instance. The open term's Γ₀ typing (⊢₂, CENSUS-S2B route T-LET's typing step) is not touched,
  and caps still ride in the dispatcher's state tuple.
- Safety only: the value is row 567.
