/-
  [row 750 crc32 stage 4a, PREDICTIONS-HARDENED-CJ-2: DERIVED from InstCv.lean by token renames (tools/mk_crc32_cvj_s4.py) for the HARDENED (`--cap-var --poison-join`) term; then by hand: `import …SrcTypedCvj`; `hbyte` on crc32_cvj_compiled, passed to cvj_value_typed]
  STATUS-vir row 575 stage 4 (PREDICTIONS-S2B-INST): crc32_z's S2B INSTANCE. On a store σ ⊎ σf whose part σ holds the buffer and
  the table, every terminating source run of the typed cap-var term is matched by a compiled run whose result words encode
  crc32_z's value. A composition of three green theorems; nothing here is about crc32's ⟶₂ steps:
  - cvj_compile_noovf (EnvCvj, stage 1);
  - its hsrc by cvj_srcInRange_typed (SrcTyped, stages 2–3), with hB from Placed's bound at b and hlen;
  - the value by cvj_value_typed (TransferCvj, row 572).
-/
import Brownfield.S2B.EnvCvj
import Brownfield.S2B.SrcTypedCvj
import Brownfield.S2B.TransferCvj

namespace Brownfield.S2BI
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

theorem crc32_cvj_compiled (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hbyte : ∀ i : Int, 0 ≤ i → i < (Lb : Int) → 0 ≤ fb (b + i) ∧ fb (b + i) ≤ 255)
    (hcrc : inRange crc = true) (hlenR : inRange len = true) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cvj_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hg : (σ ⊎ σf).R.lookup g = some 256) (hb : (σ ⊎ σf).R.lookup b = some Lb) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTyj crc len), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ k ws m', WN (lower2T Γcj (eTyj crc len) []).2 k
          (.run (lower2T Γcj (eTyj crc len) []).1 [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] [],
            scaleMem (σ ⊎ σf)) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γcj (eTyj crc len) []).2 scaleLay σ' cvjTr
          (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws := by
  intro a σ' w hs hwv
  have hB : (BitVec.ofInt 64 len).toNat ≤ 2 ^ 60 := by have := hpl b Lb hb; omega
  obtain ⟨k, ws, m', hrun, hv⟩ := cvj_compile_noovf crc len g b Lb (σ ⊎ σf) hcrc hlenR hw hpl hcl hg hb
    (Brownfield.S2BS.cvj_srcInRange_typed crc len g b (σ ⊎ σf) hB) a σ' w hs hwv
  rw [(cvj_value_typed crc len b g Lb fb fg hbyte hlen hinit σ σf hP hd hw a w σ' hs hwv).1] at hv
  exact ⟨k, ws, m', hrun, hv⟩

end Brownfield.S2BI

#check @Brownfield.S2BE.cvj_compile_noovf
#check @Brownfield.S2BT.cvj_value_typed
#check @Brownfield.S2BI.crc32_cvj_compiled
#print axioms Brownfield.S2BI.crc32_cvj_compiled
