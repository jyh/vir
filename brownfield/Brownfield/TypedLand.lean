/-
  STATUS-vir row 518 (PREDICTIONS-LAND): `land` (`int32_t land(int32_t a, int32_t b) { return (a > 0) && (b > 0); }`) through stages
  A and B, as row 517 did u32_add. T `--layer --no-default` gives `tl_land_nd` (TL_land_nd.lean): 3 tags, `cmp slt 0 a` for `a > 0`,
  and the short-circuit phi as the state's sixth component (row 516).
  - The AGENT's lift `eL` is an annotation function (`tyT`, `opTy`) applied to T's term. Its only freedom is what `lowerT` erases.
  - Stage A: `lift_eL`, `eL_typed`, `eL_wf`, `eL_fn`, `eL_ok2`, and `eL_triple` (from `Assn.emp`, C's answer on the i32 range).
  - Stage B: `land_x86_proved`, at `u32_add_x86_proved`'s standard.
  The red came first: the Triple with C's `||` answer (attempts/TypedLandMut.lean, bf-056).
-/
import Brownfield.TypedProbeX86
import Brownfield.TL_land_nd

namespace Brownfield
open VIRC VIRL1 VIRL2

set_option autoImplicit false

/-! The agent's annotation policy: an operator's result type, one function type for code values, one type for `letE`. -/
def opTy : VIRL2.Op → Ty₂
  | .m q => .base q.res
  | .alloc => VIRL2.tcap
  | .load => VIRL2.tint
  | .store => VIRL2.tcap
  | .free => VIRL2.tunit

mutual
def tyA (τf τr τe : Ty₂) : Opd → Atom₂
  | .var n => .var n
  | .const c => .const c
  | .prim p os => .prim p (tyL τf τr τe os)
  | .code false b => .lam τf (tyT τf τr τe b)
  | .code true b => .fix τf τr (tyT τf τr τe b)
  | .pair o₁ o₂ => .pair (tyA τf τr τe o₁) (tyA τf τr τe o₂)
  | .fst o => .fst (tyA τf τr τe o)
  | .snd o => .snd (tyA τf τr τe o)
  | .inl o => .inl τf (tyA τf τr τe o)
  | .inr o => .inr τf (tyA τf τr τe o)
def tyL (τf τr τe : Ty₂) : List Opd → List Atom₂
  | [] => []
  | o :: os => tyA τf τr τe o :: tyL τf τr τe os
def tyT (τf τr τe : Ty₂) : Code → Tm₂
  | .ret o => .ret (tyA τf τr τe o)
  | .letE c₁ c₂ => .letE τe (tyT τf τr τe c₁) (tyT τf τr τe c₂)
  | .letOp op os k => .letOp op (tyL τf τr τe os) (opTy op) (tyT τf τr τe k)
  | .app f x => .app (tyA τf τr τe f) (tyA τf τr τe x)
  | .ite o c₁ c₂ => .ite (tyA τf τr τe o) (tyT τf τr τe c₁) (tyT τf τr τe c₂)
  | .case o c₁ c₂ => .case (tyA τf τr τe o) (tyT τf τr τe c₁) (tyT τf τr τe c₂)
end

/-- The dispatcher's argument: pair(tag, state), the state (a, b, slot a.addr, slot b.addr, the phi, tail). -/
abbrev τL : Ty₂ := .prod VIRL2.tint (.prod b32T (.prod b32T (.prod b32T (.prod b32T (.prod (.base .bool) VIRL2.tint)))))

def eL (a b : Int) : Tm₂ := tyT τL b32T b32T (tl_land_nd a b)

/-- The lift lands exactly on T's term, for every a and b. -/
theorem lift_eL (a b : Int) : lowerT (eL a b) = tl_land_nd a b := rfl

theorem eL_frag (a b : Int) : Fragment.ok (eL a b) = true := rfl
theorem eL_wf (a b : Int) : Tm.wfB 0 (eL a b) = true := ((Bool.and_eq_true _ _).mp (eL_frag a b)).1
theorem eL_fn (a b : Int) : Tm.fnOk (eL a b) = true := ((Bool.and_eq_true _ _).mp (eL_frag a b)).2

theorem eL_ok2 (a b : Int) (ha : inRange a = true) (hb : inRange b = true) : Tm.ok2 (eL a b) = true := by
  have e : Tm.ok2 (eL a b) = (inRange a && true && (inRange b && true && true)) := rfl
  rw [e, ha, hb]; rfl

theorem me4 : Mask.empty [false, false, false, false] := me_cons (me_cons (me_cons (me_cons me_nil)))

/-- `hty`: the agent's lift is typed at ⊢₂, for every a and b. -/
theorem eL_typed (a b : Int) : HasType₂ ([] : Ctx S₂) [] (eL a b) b32T := by
  simp only [eL, tl_land_nd, tl_land_nd_body, tyT, tyA, tyL, opTy]
  exact .mop (.cons .int .nil) (.mop (.cons .int .nil) (.app (me_cons (me_cons me_nil))
    (.fix (Δ := [false, false, false, false]) (by decide) (by decide) me4 rfl
      (.ite (.prim (.cons (.fst (.var rfl (by decide))) (.cons .int .nil)))
        (.mop (.cons .bits (.cons (.fst (.snd (.var rfl (by decide)))) .nil))
          (.ite (.var rfl (by decide))
            (.app (me_cons me4) (.var rfl (by decide))
              (.pair .int (.pair (.fst (.snd (.var rfl (by decide)))) (.pair (.fst (.snd (.snd (.var rfl (by decide)))))
                (.pair (.fst (.snd (.var rfl (by decide)))) (.pair (.fst (.snd (.snd (.var rfl (by decide)))))
                  (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.var rfl (by decide)))))))) .int)))))))
            (.app (me_cons me4) (.var rfl (by decide))
              (.pair .int (.pair (.fst (.snd (.var rfl (by decide)))) (.pair (.fst (.snd (.snd (.var rfl (by decide)))))
                (.pair (.fst (.snd (.var rfl (by decide)))) (.pair (.fst (.snd (.snd (.var rfl (by decide)))))
                  (.pair .bool .int)))))))))
        (.ite (.prim (.cons (.fst (.var rfl (by decide))) (.cons .int .nil)))
          (.mop (.cons .bits (.cons (.fst (.snd (.snd (.snd (.snd (.var rfl (by decide))))))) .nil))
            (.app (me_cons me4) (.var rfl (by decide))
              (.pair .int (.pair (.fst (.snd (.var rfl (by decide)))) (.pair (.fst (.snd (.snd (.var rfl (by decide)))))
                (.pair (.fst (.snd (.snd (.snd (.var rfl (by decide)))))) (.pair (.fst (.snd (.snd (.snd (.snd
                  (.var rfl (by decide)))))))
                  (.pair (.var rfl (by decide)) .int))))))))
          (.letE (.none (.none (.none (.none .nil)))) (Or.inr (by decide))
            (.ite (.fst (.snd (.snd (.snd (.snd (.snd (.var rfl (by decide))))))))
              (.ret me4 .bits) (.ret me4 .bits))
            (.ret (me_cons me4) (.var rfl (by decide)))))))
    (.pair .int (.pair (.var rfl (by decide)) (.pair (.var rfl (by decide)) (.pair .bits (.pair .bits
      (.pair .bool .int))))))))

/-! Stage A's Triple: C's answer, from `Assn.emp`, on the i32 range. -/

/-- `icmp sgt x, 0` as T emits it, `cmp slt 0 x`: the answer is `0 < x` on the i32 range. -/
theorem cmp0 {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) :
    (MOp.cmp .slt .w32).apply [.bits .w32 (BitVec.ofNat Width.w32.n 0), .bits .w32 (BitVec.ofInt 32 x)]
      = some (.bool (decide (0 < x))) := by
  have h := cmp_slt32 (a := 0) (b := x) (by decide) (by decide) h1 h2
  rwa [show BitVec.ofInt 32 0 = (BitVec.ofNat Width.w32.n 0 : BitVec 32) by decide] at h

/-- The tail `ret (var 0)` of a `letE` whose first part answered the constant c. -/
theorem letE_ret_tail {c : VIRL2.Const} {R : Atom₂ → Assn} (hR : ∀ σ, Assn.emp σ → R (.const c) σ) :
    ∀ v, Triple ((fun w σ => w = .const c ∧ Assn.emp σ) v) ((Tm.ret (.var 0) : Tm₂).subst 0 v) R := by
  intro v σ σf hP hd hwf
  obtain ⟨rfl, hemp⟩ := hP
  exact ret_rule' (P := Assn.emp) rfl hR σ σf hemp hd hwf

/-- C's `&&`: 1 if 0 < a and 0 < b, else 0, as an int32. -/
abbrev PostLand (a b : Int) : Atom₂ → Assn :=
  fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ Assn.emp σ

theorem eL_triple (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) : Triple Assn.emp (eL a b) (PostLand a b) := by
  simp only [eL, tl_land_nd, tl_land_nd_body, tyT, tyA, tyL, opTy]
  refine mopR (vs := [.const (.int a)]) (c := .bits .w32 (BitVec.ofInt 32 a)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 a) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  refine mopR (vs := [.const (.int b)]) (c := .bits .w32 (BitVec.ofInt 32 b)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 b) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  refine app_fix_rule_gen rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  refine ite_true_rule rfl (by decide) ?_
  refine mopR (vs := [.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)), .const (.bits .w32 (BitVec.ofInt 32 a))])
    (c := .bool (decide (0 < a))) rfl (by rw [constsOf_two, Option.bind_some]; exact cmp0 ha1 ha2) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
  by_cases hA : 0 < a
  · refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hA]) ?_
    refine app_fix_rule_gen rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine mopR (vs := [.const (.bits .w32 (BitVec.ofNat Width.w32.n 0)), .const (.bits .w32 (BitVec.ofInt 32 b))])
      (c := .bool (decide (0 < b))) rfl (by rw [constsOf_two, Option.bind_some]; exact cmp0 hb1 hb2) ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine app_fix_rule_gen rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    by_cases hB : 0 < b
    · exact letE_rule (Q := fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n 1)) ∧ Assn.emp σ)
        (ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hB]) (ret_rule' rfl (fun σ h => ⟨rfl, h⟩)))
        (letE_ret_tail (fun σ h => ⟨by simp [hA, hB], h⟩))
    · exact letE_rule (Q := fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n 0)) ∧ Assn.emp σ)
        (ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hB]) (ret_rule' rfl (fun σ h => ⟨rfl, h⟩)))
        (letE_ret_tail (fun σ h => ⟨by simp [hA, hB], h⟩))
  · refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hA]) ?_
    refine app_fix_rule_gen rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    exact letE_rule (Q := fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n 0)) ∧ Assn.emp σ)
      (ite_false_rule rfl (by decide) (ret_rule' rfl (fun σ h => ⟨rfl, h⟩)))
      (letE_ret_tail (fun σ h => ⟨by simp [hA], h⟩))

/-! Stage B. -/

theorem eL_table (a b : Int) : (lower2T [] (eL a b) []).2.length = 1 := rfl

theorem inRange_i32 {x : Int} (h1 : -2147483648 ≤ x) (h2 : x < 2147483648) : inRange x = true := by
  have e : (2 : Int) ^ 63 = 9223372036854775808 := by norm_num
  simp only [inRange, decide_eq_true_eq, e]; omega

/-- **land_x86_proved.** C's `&&`, lifted from clang -O0 IR by T and the agent, through `S3.compile_x86_proved`. -/
theorem land_x86_proved (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648) (hb1 : -2147483648 ≤ b)
    (hb2 : b < 2147483648) {lay : Int → W} {m : WMem}
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {P : X86.Program} {L : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base)
    (hP : P = S3.lower3u ilen (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : S3.bytes C (S3.allCode C (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1) < 2 ^ 64)
    (hNm : S3.needW (lower2T [] (eL a b) []).1 ≤ L.bufN) (hNt : ∀ x ∈ (lower2T [] (eL a b) []).2, S3.needW x.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, P.at? a = some i → X86.canonical a = true) (hretc : X86.canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {s : X86.Cpu} (hD : S3.DriverCall L [] m s) (hrip : s.rip = base)
    (hlive : ∀ a, VIRBridge.Live Store.empty lay a → L.live a)
    {aR : Atom₂} {σ' : Store} {w : Atom₂}
    (hs : Steps₂ (eL a b, Store.empty) (.ret aR, σ')) (hev : Atom.eval aR = some w) :
    w = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ ∃ mm,
      (∃ W', S3.R3 C P L W' (X86.runP P mm s) ∧
        ((∃ ws m', W' = (.done ws, m') ∧ VRel (lower2T [] (eL a b) []).2 lay σ' b32T (valOf w) ws) ∨ W'.1 = .ovf)) ∨
      (∃ j Wr, WN (lower2T [] (eL a b) []).2 j (.run (lower2T [] (eL a b) []).1 [] [], m) Wr ∧
        S3.ResWhy L Wr.1 ∧ S3.ResExit L (X86.runP P mm s)) := by
  obtain ⟨h1, h2⟩ := eL_triple a b ha1 ha2 hb1 hb2 Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [store_empty_union_right]; exact wf_empty)
  have hNF : S3.NoFaultP [] (eL a b) Store.empty := by
    refine ⟨fun c hc => h1 c (by rw [store_empty_union_right]; exact hc), fun a' σ'' hs'' => ?_⟩
    obtain ⟨v, σq, hv, -⟩ := h2 a' σ'' (by rw [store_empty_union_right]; exact hs'')
    rw [hv]; rfl
  have hT : (lower2T [] (eL a b) []).2.length < 2 ^ 64 := by rw [eL_table]; omega
  have hx := S3.compile_x86_proved [] [] (eL a b) b32T [] [] (eL_typed a b) (eL_wf a b) (eL_fn a b)
    (eL_ok2 a b (inRange_i32 ha1 ha2) (inRange_i32 hb1 hb2)) rfl (fun _ h => by simp at h) hT .nil (layout_empty lay)
    (memRel_empty lay m) hCdef hP hC hb hNm hNt hL hcanon hretc hstub hD hrip hlive hNF
  obtain ⟨v, σq, hv, -, -, -, hq, -⟩ := h2 aR σ' (by rw [store_empty_union_right]; exact hs)
  have hwv : w = v := Option.some.inj (hev.symm.trans hv)
  exact ⟨hwv.trans hq, hx.1 aR σ' w hs hev⟩

/-- Row 517's correction (found at bf-056): TypedProbe's `eU_triple` was written with a bare `emp`, which autoImplicit bound as a
variable, so it holds for EVERY precondition. Its instance at the real `Assn.emp` is the statement RESULTS-TYPED-PROBE records. -/
theorem eU_triple_emp (a : Int) :
    Triple Assn.emp (eU a) (fun v σ => v = .const (.bits .w32 (BitVec.ofInt 32 a + 1 : BitVec 32)) ∧ Assn.emp σ) :=
  eU_triple a

end Brownfield

#check @Brownfield.eU_triple
#print axioms Brownfield.eU_triple_emp
#print axioms Brownfield.lift_eL
#print axioms Brownfield.eL_typed
#print axioms Brownfield.eL_wf
#print axioms Brownfield.eL_fn
#print axioms Brownfield.eL_ok2
#print axioms Brownfield.eL_triple
#print axioms Brownfield.eL_table
#print axioms Brownfield.land_x86_proved
