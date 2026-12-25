/-
  [row 745 m2 stage 4a, PREDICTIONS-HARDENED-MJ-2: DERIVED from X86Mv.lean by token renames for the HARDENED (`--poison-join --movechk-formed`) loop; then by hand: `hbyte` on both theorems, passed at every use]
  STATUS-vir row 600 stage 4 (PREDICTIONS-M2-X86): m2 through the x86 edge, by G (`S3.B.G.compile_x86_noovf`, X86Gen.lean) at
  m2's instance, arm (S): SAFETY ONLY, no value rewrite (sum_copy's X86Sf and D6's X86Uv, re-aimed):
  - `mj_noFaultP`: S3's NoFaultP for m2's typed instance, carried from stage 0b's `MJ.unesc_m2_cvj_safe` through their common IR
    program; uv_noFaultP's proof text after names. Its program hypothesis is the CALLER's sizing `hzc`;
  - `unesc_m2_x86j`: ONE application of G. G's `valOf w` stands: the compiled code does not fault and returns what the source
    returns, and this theorem does not say WHAT that is (arm (S), SURVEY-S2B-FIFTH Addendum 1).
-/
import Brownfield.S2B.X86Gen
import Brownfield.S2B.EnvMj
import Brownfield.S2B.SrcTypedMj
import Brownfield.S2B.TransferMj
import Brownfield.NoStick
import Brownfield.StmtId

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB

/-- S3's NoFaultP for m2's typed instance, carried from the green safety triple over eMj' through their common IR program. The
    caller's sizing hzc (a zero byte of from at some k with k + 1 ≤ Lu) is unesc_m2_cvj_safe's one program hypothesis. -/
theorem mj_noFaultP (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
    (hzc : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int))
    (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    S3.NoFaultP [.const (.cap fr), .const (.cap ua)] (eTyMj size) (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := MJ.unesc_m2_cvj_safe ua fr size Lu Lf fu ff hzc hbyte σ σf hP hd hwf
  have hns := s1_nostick (MJ.eMj' ua size fr) (mj_frag_eMj' size fr ua) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← mj_lowerT_link size fr ua] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (mj_frag_typed size fr ua) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (mj_frag_typed size fr ua) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he

/-- **unesc_m2_x86j.** Every terminating source run of m2's typed instance (sudo's unescape loop with BOTH room checks removed) is
    matched, at some x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to the
    returned value, or by a resource exit, on the CALLER's sizing alone: from holds a zero byte at some k with k + 1 ≤ Lu. No
    room check, no size bound beyond inRange, nothing of user_args's contents. From G at m2's instance, with no rewrite. -/
theorem unesc_m2_x86j (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hszR : inRange size = true)
    (hzc : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int))
    (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf)
    (hw : Store.WF (σ ⊎ σf)) (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    (hfR : (σ ⊎ σf).R.lookup fr = some Lf) (huR : (σ ⊎ σf).R.lookup ua = some Lu)
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T Γmj (eTyMj size) []).2 (lower2T Γmj (eTyMj size) []).1 base)
    (hp : p = S3.lower3u ilen (lower2T Γmj (eTyMj size) []).2 (lower2T Γmj (eTyMj size) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C (lower2T Γmj (eTyMj size) []).2 (lower2T Γmj (eTyMj size) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T Γmj (eTyMj size) []).1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ (lower2T Γmj (eTyMj size) []).2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyMj size), σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel (lower2T Γmj (eTyMj size) []).2 scaleLay σ' mjTr (valOf w) ws) ∨
        (∃ j Wr, WN (lower2T Γmj (eTyMj size) []).2 j
            (.run (lower2T Γmj (eTyMj size) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
              scaleMem (σ ⊎ σf)) Wr ∧ S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) :=
  S3.B.G.compile_x86_noovf Γmj [true, true] (eTyMj size) mjTr [.const (.cap fr), .const (.cap ua)] _
    (mj_typedB size) (mj_wfB size) (mj_fnOk size) (mj_ok2 size hszR) (mj_hlen fr ua) (mj_good fr ua)
    (mj_hT size) (envRel_cap2 hfR huR) (loader_ok hw hpl hcl).1 (loader_ok hw hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (mj_noFaultP ua fr size Lu Lf fu ff hzc hbyte σ σf hP hd hw)
    (mj_srcInRange_typed size fr ua Lf (σ ⊎ σf) hfR (by have := hpl fr Lf hfR; omega))

end Brownfield.S2BX

#print axioms Brownfield.S2BX.mj_noFaultP
#print axioms Brownfield.S2BX.unesc_m2_x86j
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.unesc_m2_x86j noallow
