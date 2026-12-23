/- STATUS-vir row 527 (PREDICTIONS-TARGET-LANDALL): land's code-size PIECES on ilen15 and base0, and the structural lemmas tried
   once before the library file. Not part of the library. The #reduce lines are LA1's measurement. Each structural lemma is tried
   by one or two tactics; a red one is a measurement here, not a defect. -/
import Brownfield.X86Concrete

set_option autoImplicit false
set_option pp.deepTerms true

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- land's context at (a, b), on ilen15 and base0. The probe's C0 is `ClP 0 0`. -/
def ClP (a b : Int) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T [] (eL a b) []).2 (lower2T [] (eL a b) []).1 base0

/-! ### LA1: the pieces -/

-- main's sizes at FREE a and b, in C0, then their sum
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
#reduce fun a b : Int => (S3.gen (ClP 0 0) 0 (lower2T [] (eL a b) []).1).map (S3.AI.size (ClP 0 0))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
#reduce fun a b : Int => ((S3.gen (ClP 0 0) 0 (lower2T [] (eL a b) []).1).map (S3.AI.size (ClP 0 0))).sum

-- the four fixed pieces in C0
#reduce S3.bytes (ClP 0 0) (S3.entryStub 0)
#reduce S3.bytes (ClP 0 0) (S3.exitCode S3.stFault)
#reduce S3.bytes (ClP 0 0) (S3.exitCode S3.stOvf)
#reduce S3.bytes (ClP 0 0) (S3.exitCode S3.stRes)

-- the table at a = b = 0: its length and the sum of gsz over it
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
#reduce (lower2T [] (eL 0 0) []).2.length
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
#reduce ((lower2T [] (eL 0 0) []).2.map fun p => S3.gsz (ClP 0 0) p.2).sum

/-! ### LA3: the generic lemmas -/

theorem bytes_entryStubP (C : S3.Ctx3) (p : W) : S3.bytes C (S3.entryStub p) = S3.bytes C (S3.entryStub 0) := by
  simp only [S3.entryStub, S3.bytes_cons, S3.bytes_nil, S3.AI.size]

theorem zipIdx_gszP (C : S3.Ctx3) (tbl : Table) :
    (tbl.zipIdx.map fun x => S3.gsz C x.1.2) = tbl.map fun p => S3.gsz C p.2 := by
  rw [show (fun x : (Bool × WCode) × Nat => S3.gsz C x.1.2) = (fun p : Bool × WCode => S3.gsz C p.2) ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst]

theorem bytes_allCodeP (C : S3.Ctx3) (tbl : Table) (main : WCode) :
    S3.bytes C (S3.allCode C tbl main) = S3.bytes C (S3.entryStub 0) + S3.bytes C (S3.exitCode S3.stFault) +
      S3.bytes C (S3.exitCode S3.stOvf) + S3.bytes C (S3.exitCode S3.stRes) + S3.gsz C main +
      (tbl.map fun p => S3.gsz C p.2).sum := by
  simp only [S3.allCode, S3.bytes_append, S3.bytes_flatMap, S3.bytes_gen, bytes_entryStubP C (S3.mainAddr C),
    zipIdx_gszP]

theorem hcanon_base0P (ilen : X86.Op → Nat) (tbl : Table) (main : WCode)
    (hb : 0x400000 + S3.bytes (S3.ctxOfU ilen tbl main base0) (S3.allCode (S3.ctxOfU ilen tbl main base0) tbl main) < 2 ^ 47) :
    ∀ x i, (S3.lower3u ilen tbl main base0).at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm (S3.ctxOfU ilen tbl main base0) base0 (S3.allCode (S3.ctxOfU ilen tbl main base0) tbl main) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-! ### LA2: the table does not depend on a and b -/

theorem tbl_lP (a b : Int) : (lower2T [] (eL a b) []).2 = (lower2T [] (eL 0 0) []).2 := by
  simp only [eL, tl_land_nd, tyT, tyA, tyL, lower2T, lower2A, lower2L, opCode]

theorem tbl_lP2 (a b : Int) : (lower2T [] (eL a b) []).2 = (lower2T [] (eL 0 0) []).2 := by
  dsimp only [eL, tl_land_nd, tyT, tyA, tyL, lower2T, lower2A, lower2L, opCode]

/-! ### the context facts that `S3.gsz_congr` and `S3.bytes_ilen` need -/

theorem ilen_lP (a b : Int) : (ClP a b).ilen = (ClP 0 0).ilen := rfl
theorem chk_lP (a b : Int) : (ClP a b).chk = (ClP 0 0).chk := rfl

theorem tblLen_lP (a b : Int) : (ClP a b).tblLen = (ClP 0 0).tblLen := by
  show (lower2T [] (eL a b) []).2.length = (lower2T [] (eL 0 0) []).2.length
  rw [tbl_lP a b]

theorem fix_lP (a b : Int) : (ClP a b).fix = (ClP 0 0).fix := by
  show (fun i => (((lower2T [] (eL a b) []).2)[i]?.map (·.1)).getD false) =
    (fun i => (((lower2T [] (eL 0 0) []).2)[i]?.map (·.1)).getD false)
  rw [tbl_lP a b]

end Brownfield

#print axioms Brownfield.bytes_entryStubP
#print axioms Brownfield.bytes_allCodeP
#print axioms Brownfield.hcanon_base0P
#print axioms Brownfield.tbl_lP
#print axioms Brownfield.tbl_lP2
#print axioms Brownfield.tblLen_lP
#print axioms Brownfield.fix_lP
