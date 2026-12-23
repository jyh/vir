# PREDICTIONS — STATUS-vir row 594, stage 1: a TypingB derivation for sum_copy's frame-cap term

Pinned 2026-12-02 by the 133rd vir head on local branch `brownfield-layer`, BEFORE any build of Brownfield/S2B/TypedSf.lean.
It imports stage 0a's probe (bf-305, queued, not yet scored) and NOT stage 0b. The template is row 585's stage 1
(Brownfield/S2B/TypedSv.lean, RESULTS-STRLCPY-TYPED: one build), re-aimed, with TypedS's checker unchanged.

## The object (committed with this pin)
**Brownfield/S2B/TypedSf.lean** (namespace `Brownfield.S2BS`, new names with an `F`/`sf` stem):
- Γf = [tcap, tcap] (Γ₀ = [CAP_buf, CAP_src]);
- `sfTa` is `inferA` of the entry's tuple under one `bits 32` bind, and `sfTr` is `bits 32`;
- `eTyF n := retypeT (sfTa, sfTr) Γf (SF.eSf n)`.

The memory population the checker meets, counted in the TL file by `grep -oF`: 2 loads, 1 store, 0 alloc, 0 free.

## Predictions
| id | prediction |
|---|---|
| SY1 | `lift_tyF`: `lowerT (eTyF n) = tl_sum_copy_fcv n` by `rfl`, for every n. |
| SY2 | **`sf_typedB`: `HasTypeB Γf [true, true] (eTyF n) sfTr` for every n, by `checkT_sound` and `rfl`.** The frame is a Γ₀ cap like src, so TypedS's checker needs no change. This is the stage the frame route was chosen for: slot 6 is a cap at every jump, where the alloc term's int-then-cap slot is untypable (DESIGN-ALLOC §1). |
| SY3 | Three controls, each `= false` by `rfl`: (a) the `tunit` lift fails the checker; (b) a `tint` result fails; (c) crc32's store-refusing checker (S2BT) fails, because the term has one store. |
| SY4 | `ownF_untracked`: the checker passes with Γ₀'s mask [false, false]. TypingB tracks no ownership, as in TS5. |
| SY5 | `sf_wfB` (`Tm.wfB 2`) and `sf_fnOk` by `rfl`. |
| SY6 | **One build, `saltbuild EXIT=0`** (target Brownfield.S2B.TypedSf, `ticket P2`), 0 errors in both orders. Every printed lemma is on at most [propext] (TypedSv's were). At most 2 builds, and 0 existing files edited after this pin. |

## What would show this file wrong
- SY2 failing: the frame's cap breaks TypingB somewhere the slot argument did not see;
- a control that passes;
- a checker edit.
