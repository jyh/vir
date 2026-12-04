# PREDICTIONS — STATUS-vir row 705, its last stage: the fix packet's ITEM 5 at the x86 we proved (Item5X86Up)

Pinned 2026-12-04 by the 168th vir head on local branch `brownfield-layer`, BEFORE Item5X86Up exists. It is CONDITIONAL on stage 4
(PREDICTIONS-SUDO-P1-X86) going green, and so on 0b–3; none of their builds has finished at this pin. PRICE-SUDO-ITEM5-X86 is the
plan: item 5 at x86 can say only that, on the domain, the compiled runs of p1 and p2 both RETURN `valOf vT`. No x86 theorem here
carries a region's contents; the bytes are item 5 at L2 (row 704's `unesc_item5`).

## The object
- **`Brownfield/S2B/Item5X86Up.lean`** (`Brownfield.S2BX`, 100 lines), written by **tools/mk_unesc_p1_item5.py** from two scored
  statements, D6's `unesc_x86` (X86Uv) and p1's `unesc_p1_x86_value` (X86Up, stage 4); neither file is edited:
  - **`unesc_x86_vT`**: unesc_x86's statement with `hSD` added and the value `valOf vT` (literal blocks). Its proof: unesc_x86 at
    its own 37 explicit binders (parsed from its statement), then `simp only [vOfP, if_pos hSD] at h` (vOfP S D is
    `if S.length ≤ D then vT else vF`), then `exact ⟨mm, h⟩`.
  - **`unesc_item5_x86`**: the shared explicit source binders (p1's 26 = 39 − 13 layout hypotheses; they include
    unesc_x86_vT's 25 = 38 − 13, plus hnb), then p1's x86 binders with every
    x86 parameter subscripted ₁, then p2's with ₂ (19 names each: ilen base C p Ly cpu and the 13 layout hypotheses); the conclusion
    is p1's (₁) ∧ unesc_x86_vT's (₂). The proof is the anonymous pair: unesc_p1_x86_value at its 39 explicit binders and
    unesc_x86_vT at its 38, each list parsed from the theorem's own statement text.
- **`attempts/Item5X86UpMutH.lean`** (PI4, one line, :46): unesc_x86_vT's simp without `if_pos hSD`.

## Measured before this pin (no Lean)
- The dry run: 100 lines, 8,711 B. Each x86 name occurs equally often in its ₁ and ₂ forms (grep -oF, per name; `sort | uniq`
  folds the two subscripts together in this locale, so it was not used). Γp appears only in p1's half and Γu (22) only in p2's.
- **The generator's first dry run was wrong, and its own output showed it:** renaming the x86 parameter `p` also hit the `p` of
  `Γp`, writing `Γp₁`, because its word boundary excluded only ASCII letters. The boundary is now Unicode `\w`. Nothing had been
  written.
- Sites: the simp line is :46; unesc_x86_vT's `exact ⟨mm, h⟩` is :47, its `h` at :47:13.

## Predictions
| id | prediction |
|---|---|
| PI1 | `unesc_x86_vT` is GREEN on the three axioms: one application of `unesc_x86`, one `simp only [vOfP, if_pos hSD]`, one `exact`. |
| PI2 | **`unesc_item5_x86` is GREEN** on the three axioms as the anonymous pair, with no tactic and no new lemma. |
| PI3 | **Budget:** 100 lines; ≤ 2 builds to green at P2 on committed sources (≤ 3 with the red); 0 edits to existing files; 0 hand edits to the generated file. |
| PI4 | **The red** (attempts/Item5X86UpMutH.lean, audit mode): **ONE error, at :47:13**, the `h` of `exact ⟨mm, h⟩` (its value is `valOf (if … then vT else vF)`, not `valOf vT`: the domain's size clause is load-bearing for p2's value). 0 errors in unesc_item5_x86, which elaborates against unesc_x86_vT's stated type. The rule is DC6's measured one (a final `exact` whose argument mismatches: one error, at the argument). |

Builds: `PRIO=P2 ./logged-build.sh bf-410 Brownfield.S2B.Item5X86Up`, then `PRIO=P2 ./logged-build.sh bf-411
attempts/Item5X86UpMutH.lean`, after bf-408 reads green.

## What would show this file wrong
- a premise either half needs that the shared binders do not supply;
- an x86 parameter shared between the halves (each program has its own layout, code and cpu);
- any axiom beyond the three; a hand edit to the generated file;
- this file edited after Item5X86Up exists (an addendum for an earlier stage's red is allowed, dated).
