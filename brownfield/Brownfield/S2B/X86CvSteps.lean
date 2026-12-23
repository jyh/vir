/-
  STATUS-vir row 992 (PREDICTIONS-STEPS-CRC32): HOW SOON zlib's crc32_z, compiled, reaches the CRC-32 of its buffer: within
  `22247 + 939 * len` steps of the x86 model. The premises are those of `crc32_x86_reaches` (row 991); none is added.
  - `cvT`: a claim for each of the dispatcher's ten labels, two numbers a and b with "from here at most a + b * x steps, x bytes being left". The loop of 8
    bytes (labels 3 and 4) takes 7,512 steps a trip, 939 for a byte; the loop for the last bytes (6 and 7) takes 3,146 for one byte, 7 times at most.
    The numbers were worked out from the prices that the checker's own functions print; nothing rests on how they were found.
  - `cv_labels`: the checker of StepsCheck.lean accepts them. The kernel evaluates it on the compiled code, with crc and len left as variables.
-/
import Brownfield.StepsCheck
import Brownfield.S2B.X86CvReaches

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB
open Brownfield.CRS (crc32Val)

/-- The claims, label by label: the word that holds the length left, a, b, and the interval of that length. At label 0 the length is still in the C
    parameter's word, 2; later it is in the copy that counts down, 5. Label 1 is the return for a null buffer, which no run reaches. -/
def cvT : List NS.Ent :=
  [⟨2, 22162, 939, 0, 2 ^ 64⟩, ⟨5, 1284, 0, 0, 2 ^ 64⟩, ⟨5, 21570, 939, 0, 2 ^ 64⟩, ⟨5, 20575, 939, 0, 2 ^ 64⟩, ⟨5, 19436, 939, 8, 2 ^ 64⟩,
    ⟨5, 3987, 3146, 0, 7⟩, ⟨5, 2909, 3146, 0, 7⟩, ⟨5, 1655, 3146, 1, 7⟩, ⟨5, 1655, 0, 0, 2 ^ 64⟩, ⟨5, 436, 0, 0, 2 ^ 64⟩]

/-- One function in the table, the dispatcher, with 12 words of argument. -/
def cvP : NS.Par := ⟨1, 0, 12, cvT⟩

/-- The dispatcher's code. -/
def cvBody (crc len : Int) : WCode :=
  match (lower2T Γc (eTy crc len) []).2 with
  | (_, b) :: _ => b
  | [] => .ret (.imm [])

set_option maxRecDepth 200000 in
theorem cv_len (crc len : Int) : (lower2T Γc (eTy crc len) []).2.length = cvP.nt := by by_kernel

set_option maxRecDepth 200000 in
theorem cv_body (crc len : Int) : (lower2T Γc (eTy crc len) []).2[cvP.idx]? = some (true, cvBody crc len) := by by_kernel

set_option maxRecDepth 200000 in
/-- The checker accepts all ten claims. -/
theorem cv_labels (crc len : Int) : NS.labels cvP (cvBody crc len) cvP.T 0 = true := by by_kernel

set_option maxRecDepth 200000 in
/-- The main code goes to label 0 with len, at a price of 82. -/
theorem cv_start (crc len : Int) : NS.start cvP (lower2T Γc (eTy crc len) []).1 4 = some (82, 0, BitVec.ofInt 64 len) := by by_kernel

/-- Every run of the word program costs at most 22,244 + 939 * len. -/
theorem cv_cheap (crc len : Int) (ρ₀ : List W) (hn : ρ₀.length = 4) (m : WMem) :
    NS.Cheap (lower2T Γc (eTy crc len) []).2 (22244 + 939 * (BitVec.ofInt 64 len).toNat) (.run (lower2T Γc (eTy crc len) []).1 ρ₀ [], m) := by
  have h := NS.cheap_main (cv_len crc len) (cv_body crc len) (cv_labels crc len) (cv_start crc len)
    (e := ⟨2, 22162, 939, 0, 2 ^ 64⟩) rfl (Nat.zero_le _) (le_of_lt (BitVec.ofInt 64 len).isLt) hn m
  intro n W₁ hr
  obtain ⟨t, h1, h2⟩ := h n W₁ hr
  exact ⟨t, by simp only at h1; omega, h2⟩

/-- **crc32_x86_steps.** From any buffer and any length within it, the compiled crc32_z reaches, after at most 22,247 + 939 * len steps of the x86
    model, a state that holds the CRC-32 of the buffer as its answer. It says nothing of the machine's memory besides. -/
theorem crc32_x86_steps (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)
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
    (hrip : s.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → L.live a)
    (hEnv : 8 * 258 ≤ L.env0.toNat - L.envLo.toNat) (hStk : 16 * (1 + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) :
    ∃ σ' mm, mm ≤ 22247 + 939 * (BitVec.ofInt 64 len).toNat ∧ (∃ ws m', S3.R3 C p L (.done ws, m') (X86.runP p mm s) ∧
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
  obtain ⟨t, ht, hcost⟩ := cv_cheap crc len _ rfl _ _ _ hrun
  rcases NS.s3_refines_n
    (I₀ := (.run (lowerT (eTy crc len)) (([.const (.cap g), .const (.cap b)] : List Atom₂).map valOf) [], σ ⊎ σf))
    hCdef hp hC hbytes (cv_hT crc len) hNm hNt hL hcanon hretc hstub hD hrip h0 hlive
    (fun k W₁ hk => S3.B.word_no_fault Γc [true, true] (eTy crc len) cvTr [.const (.cap g), .const (.cap b)] _
      (cv_typedB crc len) (cv_wfB crc len) (cv_fnOk crc len) (cv_ok2 crc len hcrc hlenR) (cv_hlen g b) (cv_good g b)
      (cv_hT crc len) (envRel_cap2 hg hb) hL' hM hNF hk) hcost with ⟨mm, hmm, hR⟩ | ⟨j, Wr, hW, hr⟩
  · exact ⟨σ', mm, by omega, ws, m', hR, hv⟩
  · exact absurd hr (RT.roomy_noRes (cv_roomy crc len) rfl hEnv hStk j Wr hW)

end Brownfield.S2BX

#print axioms Brownfield.S2BX.cv_labels
#print axioms Brownfield.S2BX.cv_start
#print axioms Brownfield.S2BX.crc32_x86_steps
