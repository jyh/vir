# RESULTS — STATUS-vir row 599, arm (V): sum_copy's alloc term and frame term from ONE store (PREDICTIONS-ALLOC-LINK, aafca5e)

Scored by the 134th vir head on local branch `brownfield-layer`. The order:
1. the design (277d154);
2. the pin (aafca5e);
3. AllocLinkSf and AL4's red, by tools/mk_alloc_link_red.py (c9d74a8);
4. bf-315 green and bf-317 the red.

**GREEN at the FIRST build** (bf-315: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; AllocLinkSf built in 1.0 s).
- `Brownfield.SFL.alloc_frame_triples`: under BF5's contract, T's DEFAULT sum_copy term (alloc 16 … free) and its FRAME term
  (the one the x86 chain proves) both satisfy a triple at the ONE precondition `RegionAt p L f ∗ RegionAt pb 16 g`.
- `Brownfield.SFL.alloc_frame_value`: from one store with any frame, every `ret` of either term evaluates to
  `b32 (sumTo f p (min n 16))`. Neither faults.
- Both are on `[propext, Classical.choice, Quot.sound]`.

## Scored
| id | measured | verdict |
|---|---|---|
| AL1 | `alloc_frame_triples` is green by the pair `⟨VIRL2.frame (RegionAt pb 16 g) (greenL …), SF.greenF …⟩`, one term with no tactic, on the three axioms. **`frame` applied to greenL as stated**, with no side condition. | **HOLDS** |
| AL2 | `alloc_frame_value` is green on the three axioms. Its hypotheses are BF5's four, the one store (hP, hd, hwf) and the two runs. **No hypothesis names g's contents or the alloc term's fresh base.** No new rule. | **HOLDS** |
| AL3 | **38 lines** (≤ 50). **1 green build plus 1 red** (bf-315, bf-317), each `ticket P2` on committed sources. 0 edits to existing files. | **HOLDS** |
| AL4 | attempts/AllocLinkSfMut.lean (:19, `VIRL2.frame (RegionAt pb 16 g)` removed), bf-317 `saltbuild EXIT=1`. **ONE error, at :19:3, the pair**: `Application type mismatch`, because greenL has type `Triple (RegionAt p L f) …`, which is not the shared precondition. 0 errors in alloc_frame_value, and 0 in the other order. | **HOLDS** |

## Reading
- **The value half of T's alloc→frame step is closed at BF5's contract.** The program T emits by default and the program the x86
  chain proves start from the same store. Neither faults, and they return the same value. So sumcopy_x86's value (row 596
  stage 4) is the default term's value too.
- **The frame rule is what puts them on one store** (AL4). Without it, greenL speaks of a store without the frame.

## Limits (DESIGN-ALLOC-LINK §2 (V))
- It holds under BF5's contract only, which the x86 claim assumes too.
- It is partial ("if both return") and states no step correspondence. The frame term writes into pb; the alloc term writes into
  a fresh region it frees.
- Arm (S), the run-level refinement, is priced at about 15–40 builds and left unbuilt.
