/-
  STATUS-vir row 527 (PREDICTIONS-TARGET-LANDALL LA3): code-size facts for EVERY S3 program on base0. No program is named.
  - `bytes_allCode`: the whole code's bytes are the four fixed pieces, `gsz` of main, and `gsz` summed over the table
    (S3's `bytes_append`, `bytes_gen` and `bytes_flatMap`, with the entry stub's size independent of main's address).
  - `hcanon_base0`: for every lower3u program at base0, every fetched address is canonical once the code fits below 2^47
    (evidence's READ-524 NOTE: row 524's hcanon_l was hcanon_u copied).
-/
import Brownfield.X86Concrete

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The entry stub's size does not depend on main's address (its call is a fixed-length rel32). -/
theorem bytes_entryStub (C : S3.Ctx3) (p : W) : S3.bytes C (S3.entryStub p) = S3.bytes C (S3.entryStub 0) := by
  simp only [S3.entryStub, S3.bytes_cons, S3.bytes_nil, S3.AI.size]

theorem zipIdx_gsz (C : S3.Ctx3) (tbl : Table) :
    (tbl.zipIdx.map fun x => S3.gsz C x.1.2) = tbl.map fun p => S3.gsz C p.2 := by
  rw [show (fun x : (Bool × WCode) × Nat => S3.gsz C x.1.2) = (fun p : Bool × WCode => S3.gsz C p.2) ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst]

/-- **bytes_allCode.** For every context, table and main code: the bytes of the whole code, structurally. -/
theorem bytes_allCode (C : S3.Ctx3) (tbl : Table) (main : WCode) :
    S3.bytes C (S3.allCode C tbl main) = S3.bytes C (S3.entryStub 0) + S3.bytes C (S3.exitCode S3.stFault) +
      S3.bytes C (S3.exitCode S3.stOvf) + S3.bytes C (S3.exitCode S3.stRes) + S3.gsz C main +
      (tbl.map fun p => S3.gsz C p.2).sum := by
  simp only [S3.allCode, S3.bytes_append, S3.bytes_flatMap, S3.bytes_gen, bytes_entryStub C (S3.mainAddr C), zipIdx_gsz]

/-- **hcanon_base0.** For every lower3u program at base0: if its code fits below 2^47, every address it fetches is canonical. -/
theorem hcanon_base0 (ilen : X86.Op → Nat) (tbl : Table) (main : WCode)
    (hb : 0x400000 + S3.bytes (S3.ctxOfU ilen tbl main base0) (S3.allCode (S3.ctxOfU ilen tbl main base0) tbl main) < 2 ^ 47) :
    ∀ x i, (S3.lower3u ilen tbl main base0).at? x = some i → X86.canonical x = true := by
  intro x i h
  have hm : (x, i) ∈ S3.asm (S3.ctxOfU ilen tbl main base0) base0 (S3.allCode (S3.ctxOfU ilen tbl main base0) tbl main) :=
    X86.at?_mem_at h
  have hb0 : base0.toNat = 0x400000 := by decide
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

end Brownfield

#print axioms Brownfield.bytes_entryStub
#print axioms Brownfield.zipIdx_gsz
#print axioms Brownfield.bytes_allCode
#print axioms Brownfield.hcanon_base0
