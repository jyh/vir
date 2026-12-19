/-
  STATUS-vir row 994 (PREDICTIONS-FIELD-READS): zlib's crc32_z, compiled, and then passed through `optC` (FieldReads.lean), which removes the copies of
  its field reads. The program has 3,210 instructions where the old one has 16,302, and it reaches the CRC-32 of its buffer within `3458 + 296 * len` steps
  of the x86 model, where the old one's number is 22247 + 939 * len.
  `crc32_x86_fast`'s premises are those of `crc32_x86_steps` with the new program, `fTbl` and `fMain`, in place of the old one. Its statement is written by a
  script from that one.
-/
import Brownfield.FieldReads
import Brownfield.S2B.X86CvSteps

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

/-- The new program: the compiled one after the pass. -/
def fTbl (crc len : Int) : Table := FR.optT (lower2T Γc (eTy crc len) []).2
def fMain (crc len : Int) : WCode := FR.optC (lower2T Γc (eTy crc len) []).1

/-- The claims, label by label, as `cvT` has them for the old program. -/
def fT : List NS.Ent :=
  [⟨2, 3373, 296, 0, 2 ^ 64⟩, ⟨5, 248, 0, 0, 2 ^ 64⟩, ⟨5, 3289, 296, 0, 2 ^ 64⟩, ⟨5, 3154, 296, 0, 2 ^ 64⟩, ⟨5, 3005, 296, 8, 2 ^ 64⟩,
    ⟨5, 713, 624, 0, 7⟩, ⟨5, 561, 624, 0, 7⟩, ⟨5, 367, 624, 1, 7⟩, ⟨5, 367, 0, 0, 2 ^ 64⟩, ⟨5, 156, 0, 0, 2 ^ 64⟩]

def fP : NS.Par := ⟨1, 0, 12, fT⟩

set_option maxRecDepth 200000 in
theorem f_len (crc len : Int) : (fTbl crc len).length = fP.nt := by by_kernel

set_option maxRecDepth 200000 in
theorem f_body (crc len : Int) : (fTbl crc len)[fP.idx]? = some (true, FR.optC (cvBody crc len)) := by by_kernel

set_option maxRecDepth 200000 in
/-- The checker, unchanged, accepts all ten claims about the new program. -/
theorem f_labels (crc len : Int) : NS.labels fP (FR.optC (cvBody crc len)) fP.T 0 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem f_start (crc len : Int) : NS.start fP (fMain crc len) 4 = some (82, 0, BitVec.ofInt 64 len) := by by_kernel

set_option maxRecDepth 200000 in
/-- The new program needs no more room than the old one. -/
theorem f_roomy (crc len : Int) : RT.roomy 12 258 1 (fTbl crc len) (fMain crc len) 4 = true := by by_kernel

/-- Every run of the new word program costs at most 3,455 + 296 * len. -/
theorem f_cheap (crc len : Int) (ρ₀ : List W) (hn : ρ₀.length = 4) (m : WMem) :
    NS.Cheap (fTbl crc len) (3455 + 296 * (BitVec.ofInt 64 len).toNat) (.run (fMain crc len) ρ₀ [], m) := by
  have h := NS.cheap_main (f_len crc len) (f_body crc len) (f_labels crc len) (f_start crc len)
    (e := ⟨2, 3373, 296, 0, 2 ^ 64⟩) rfl (Nat.zero_le _) (le_of_lt (BitVec.ofInt 64 len).isLt) hn m
  intro n W₁ hr
  obtain ⟨t, h1, h2⟩ := h n W₁ hr
  exact ⟨t, by simp only at h1; omega, h2⟩

/-- **crc32_x86_fast.** From any buffer and any length within it, the new program reaches, after at most 3,458 + 296 * len steps of the x86 model, a
    state that holds the CRC-32 of the buffer as its answer. It says nothing of the machine's memory besides. -/
theorem crc32_x86_fast (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
    (hcrc : inRange crc = true) (hlenR : inRange len = true) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)
    (hinit : ∀ j : Nat, j < 256 → fg (g + j) = tl_crc32_cv_crc_table_init.getD j 0)
    (σ σf : Store) (hP : (RegionAt b Lb fb ∗ RegionAt g 256 fg) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hg : (σ ⊎ σf).R.lookup g = some 256) (hb : (σ ⊎ σf).R.lookup b = some Lb)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (fTbl crc len) (fMain crc len) base)
    (hp : p = S3.lower3u ilen (fTbl crc len) (fMain crc len) base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (fTbl crc len) (fMain crc len)) < 2 ^ 64)
    (hNm : S3.needW (fMain crc len) ≤ L.bufN)
    (hNt : ∀ x ∈ (fTbl crc len), S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [scaleLay g, BitVec.ofNat 64 256, scaleLay b, BitVec.ofNat 64 Lb] (scaleMem (σ ⊎ σf)) s)
    (hrip : s.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a)
    (hEnv : 8 * 258 ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∃ σ' mm, mm ≤ 3458 + 296 * (BitVec.ofInt 64 len).toNat ∧ (∃ ws m', S3.R3 C p L (.done ws, m') (X86.runP p mm s) ∧
          VIRC.B.VRel (lower2T Γc (eTy crc len) []).2 scaleLay σ' cvTr
            (valOf (.const (.bits .w64 (crc32Val crc fb b (BitVec.ofInt 64 len).toNat)) : Atom₂)) ws) := by
  obtain ⟨a, w, σ', hs, hwv⟩ := cv_typed_halts crc len b g Lb fb fg hlen hinit σ σf hP hd hw
  obtain ⟨hL', hM⟩ := loader_ok hw hpl hcl
  have hNF := cv_noFaultP crc len g b Lb fb fg hlen hinit σ σf hP hd hw
  have h0 := VIRC.B.s2_init Γc [true, true] (eTy crc len) cvTr
    (([.const (.cap g), .const (.cap b)] : List Atom₂).map valOf) _ (cv_typedB crc len) (cv_wfB crc len) (cv_fnOk crc len)
    (cv_ok2 crc len hcrc hlenR) (envRel_cap2 hg hb) hL' hM
  obtain ⟨k, ws, m', hrun, hv⟩ := Brownfield.S2BI.crc32_cv_compiled crc len g b Lb fb fg hcrc hlenR hlen hinit σ σf hP hd hw
    hpl hcl hg hb a σ' w hs hwv
  have hnew := FR.opt_run hrun (by simp)
  obtain ⟨t, ht, hcost⟩ := f_cheap crc len _ rfl _ _ _ hnew
  rcases FR.s3_refines_opt
    (I₀ := (.run (lowerT (eTy crc len)) (([.const (.cap g), .const (.cap b)] : List Atom₂).map valOf) [], σ ⊎ σf))
    hCdef hp hC hbytes (cv_hT crc len) hNm hNt hL hcanon hretc hstub hD hrip h0 hlive
    (fun k W₁ hk => S3.B.word_no_fault Γc [true, true] (eTy crc len) cvTr [.const (.cap g), .const (.cap b)] _
      (cv_typedB crc len) (cv_wfB crc len) (cv_fnOk crc len) (cv_ok2 crc len hcrc hlenR) (cv_hlen g b) (cv_good g b)
      (cv_hT crc len) (envRel_cap2 hg hb) hL' hM hNF hk) hrun hcost with ⟨mm, hmm, hR⟩ | ⟨j, Wr, hW, hr⟩
  · exact ⟨σ', mm, by omega, ws, m', hR, hv⟩
  · exact absurd hr (RT.roomy_noRes (f_roomy crc len) rfl hEnv hStk j Wr hW)

set_option maxRecDepth 200000 in
/-- PX3: one step less for a byte, and the checker refuses. -/
theorem f_px3 (crc len : Int) : NS.labels ⟨1, 0, 12, fT.map fun e => { e with b := if e.b = 296 then 295 else e.b }⟩ (FR.optC (cvBody crc len))
    (fT.map fun e => { e with b := if e.b = 296 then 295 else e.b }) 0 = false := by by_kernel

end Brownfield.S2BX

#print axioms Brownfield.S2BX.f_labels
#print axioms Brownfield.S2BX.f_roomy
#print axioms Brownfield.S2BX.crc32_x86_fast
#print axioms Brownfield.S2BX.f_px3
