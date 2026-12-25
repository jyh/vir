/-
  STATUS-vir row 991 (PREDICTIONS-TOTAL-OF): zlib's crc32_z RETURNS, and so does its compiled program.
  `crc32_x86` (X86Cv.lean:40) speaks of every source run that returns, and did not say that there is one. Here:
  - `crc32_cv_total`: the L2 theorem `crc32_cv_value` with the total triple, from its own proof term by `totalise` (TotalOf.lean);
  - `halts_of_link`: two L2 programs with one IR program return together (S1's two directions), GENERIC;
  - `crc32_x86_total`: `crc32_x86`'s premises, none added, and a conclusion that is no longer about "every run that returns":
    the compiled program reaches the CRC-32, or stops out of room. That the buffer and the table are unchanged is said of the source's
    store only (σq): nothing here ties σq to the machine's memory.
-/
import Brownfield.TotalOf
import Brownfield.S2B.X86Cv

totalise Brownfield.CVV.crc32_cv_value

namespace Brownfield.TH
open VIRC VIRL1 VIRL2

/-- Two L2 programs with the same IR program return together: one that returns, with a value, gives a return of the other. -/
theorem halts_of_link {e e' : Tm₂} (hok : Fragment.ok e = true) (hok' : Fragment.ok e' = true) (hl : lowerT e = lowerT e')
    {P : Assn} {Q : Atom₂ → Assn} (h : TripleH P e' Q) {σ σf : Store} (hP : P σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) : ∃ a w σ', Steps₂ (e, σ ⊎ σf) (.ret a, σ') ∧ Atom.eval a = some w := by
  obtain ⟨a, σ', hs⟩ := h.2 σ σf hP hd hw
  obtain ⟨v, -, hv, -⟩ := (h.1 σ σf hP hd hw).2 a σ' hs
  obtain ⟨n, hI⟩ := (s1_refines e' hok' (σ ⊎ σf)).2.1 a σ' v hs hv
  rw [← hl] at hI
  obtain ⟨a', w, hs', hw', -⟩ := s1_converse e hok (σ ⊎ σf) hI
  exact ⟨a', w, σ', hs', hw'⟩

end Brownfield.TH

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

/-- zlib's crc32_z returns the CRC-32 of buf[0, len), and both regions are unchanged: the run REACHES a `ret`. -/
theorem crc32_cv_total (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0) :
    TH.TripleH (RegionAt b Lb fb ∗ RegionAt g 256 fg) (CVS.eCv' crc b len g)
      (CRV.PostCV b g Lb fb fg (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) :=
  CVV.crc32_cv_value.tot crc len b g Lb fb fg hlen hinit

/-- The typed instance that the compiler was given returns too. -/
theorem cv_typed_halts (crc len b g : Int) (Lb : Nat) (fb fg : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf) (hw : Store.WF (σ ⊎ σf)) :
    ∃ a w σ', Steps₂ (instL 0 [.const (.cap g), .const (.cap b)] (eTy crc len), σ ⊎ σf) (.ret a, σ') ∧
      Atom.eval a = some w :=
  TH.halts_of_link (cv_frag_typed crc len g b) (cv_frag_eCv' crc len g b) (cv_lowerT_link crc len g b)
    (crc32_cv_total crc len b g Lb fb fg hlen hinit) hP hd hw

/-- **crc32_x86_total.** From any buffer and any length within it, the compiled crc32_z reaches, after some number of x86 steps, a
    state that holds the CRC-32 of the buffer as its answer, or it stops out of room. The conjuncts on σq are about the SOURCE's store, in which
    both regions are unchanged; they say nothing of the machine's memory. -/
theorem crc32_x86_total (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hcrc : inRange crc = true) (hlenR : inRange len = true) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hg : (σ ⊎ σf).R.lookup g = some 256) (hb : (σ ⊎ σf).R.lookup b = some Lb)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γc (eTy crc len) []).2 (lower2T Γc (eTy crc len) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γc (eTy crc len) []).2 (lower2T Γc (eTy crc len) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γc (eTy crc len) []).2 (lower2T Γc (eTy crc len) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γc (eTy crc len) []).1 ≤ L.bufN)
    (hNt : ∀ x ∈ (lower2T Γc (eTy crc len) []).2, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] (scaleMem (σ ⊎ σf)) s)
    (hrip : s.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a) :
    ∃ σq mm, (RegionAt b Lb fb ∗ RegionAt g 256 fg) σq ∧ Store.Disj σq σf ∧
      ((∃ ws m', S3.R3 C p L (.done ws, m') (X86.runP p mm s) ∧
          VIRC.B.VRel (lower2T Γc (eTy crc len) []).2 scaleLay (σq ⊎ σf) cvTr
            (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws) ∨
        (∃ j Wr, WN (lower2T Γc (eTy crc len) []).2 j
            (.run (lower2T Γc (eTy crc len) []).1 [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy L Wr.1 ∧ S3.ResExit L (X86.runP p mm s))) := by
  obtain ⟨a, w, σ', hs, hwv⟩ := cv_typed_halts crc len b g Lb fb fg hlen hinit σ σf hP hd hw
  obtain ⟨-, σq, hdq, rfl, hR⟩ := cv_value_typed crc len b g Lb fb fg hlen hinit σ σf hP hd hw a w σ' hs hwv
  obtain ⟨mm, h⟩ := crc32_x86 crc len g b Lb fb fg hcrc hlenR hlen hinit σ σf hP hd hw hpl hcl hg hb hCdef hp hC hbytes hNm
    hNt hL hcanon hretc hstub hD hrip hlive a (σq ⊎ σf) w hs hwv
  exact ⟨σq, mm, hR, hdq, h⟩

end Brownfield.S2BX

#check @Brownfield.S2BX.crc32_cv_total
#print axioms Brownfield.TH.halts_of_link
#print axioms Brownfield.S2BX.crc32_cv_total
#print axioms Brownfield.S2BX.cv_typed_halts
#print axioms Brownfield.S2BX.crc32_x86_total
