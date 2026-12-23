# PREDICTIONS — STATUS-vir row 575, stage 4: crc32_z's S2B INSTANCE (compiled run returns the crc32 value)

Pinned 2026-12-02 by the 128th vir head on local branch `brownfield-layer`, BEFORE any Lean for this stage. Stages 1–3 are green
(receipts bf-232 and bf-241). SB4's mutant (stage 3) is queued and unread. This stage depends on no mutant's outcome.

## The object (committed before its first build)
**`Brownfield/S2B/InstCv.lean`**, which imports EnvCv, SrcTyped and TransferCv. It states, for crc32_z's cap-var instance on a
store σ ⊎ σf whose part σ holds the buffer and the table:

```
theorem crc32_cv_compiled (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hcrc : inRange crc = true) (hlenR : inRange len = true) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hg : (σ ⊎ σf).R.lookup g = some 256) (hb : (σ ⊎ σf).R.lookup b = some Lb) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γc (eTy crc len) []).2 k
          (.run (lower2T Γc (eTy crc len) []).1 [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] [],
            scaleMem (σ ⊎ σf)) (.done ws, m') ∧
        VRel (lower2T Γc (eTy crc len) []).2 scaleLay σ' cvTr
          (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws
```

Its proof is a composition of three green theorems, with nothing about crc32's ⟶₂ steps:
- `cv_compile_noovf` (EnvCv, stage 1) at the store σ ⊎ σf;
- its `hsrc := cv_srcInRange_typed crc len g b (σ ⊎ σf) hB` (SrcTyped, stages 2–3);
- `hB : (BitVec.ofInt 64 len).toNat ≤ 2 ^ 60`, from `Placed`'s bound at `b` (`hpl b Lb hb : 0 ≤ b ∧ b + Lb ≤ 2⁶⁰`) and `hlen`, by `omega`;
- `cv_value_typed` (TransferCv, row 572)'s first conjunct, `valOf w = valOf (crc32's word)`, rewriting the VRel.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| SI1 | InstCv.lean is GREEN within ≤ 3 builds and is ≤ 45 lines. `crc32_cv_compiled` prints axioms within `[propext, Classical.choice, Quot.sound]`. | EXIT and axioms lines, `wc -l` |
| SI2 | The proof cites exactly `cv_compile_noovf`, `cv_srcInRange_typed` and `cv_value_typed`, and reads `Placed` once (for hB). It adds NO lemma and NO ⟶₂ step about crc32. hB takes ONE `omega`. | the proof text |
| SI3 | **Statement identity.** The conclusion is `cv_compile_noovf`'s at σ ⊎ σf with `valOf w` replaced by `valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)))`, the value `cv_value_typed` names. It is read off `#check` of the three, in the same build. | the `#check` lines |
| SI4 | **A red, pinned after the green and before its run.** `hlen` is removed from the hypotheses. The build is RED at exactly TWO sites in InstCv.lean: hB's `omega` and `cv_value_typed`'s `hlen` argument. The exact lines are computed from the green file at the pin. | the error lines |

## What would show this wrong
- SI2 needs a ⟶₂ lemma: the three stages do not compose as stated, and one stage's statement is not what the next one needs.
- SI3 differs: the value `cv_value_typed` proves is not the value the compiled run's VRel speaks of. That is a statement
  mismatch, to be reported, never patched around.
- SI4 reds anywhere but the two sites: `hlen` is used somewhere it was not stated to be.

## Limits
- The hypotheses are over the WHOLE store σ ⊎ σf: `WF`, `Placed`, `CellsInR`, and the two lookups beside the RegionAt facts on
  σ. Deriving the lookups from RegionAt is not done here.
- `Placed` is LoaderB's 2⁶⁰ layout bound, which is the x86 placement's assumption. It is not derived.
- VRel at a word type says the compiled words ENCODE the value. Reading the 64-bit word out is the x86 edge (row 576, S3),
  not this stage.
- Builds are brownfield (O111): ticket P2.
