/-
  STATUS-vir row 744 step 5, a MEASUREMENT before its pin (no object yet): crc32_z's cap-var instance `eTy 0 2` on the buffer
  "a" (X86WitZv's σZ: p0Z, Lb = 2) ⊎ a 256-cell table region at gT = 0x0E000000 holding zlib's CRC table, built by inserting
  the table's 256 values (`insT`). Γ₀ = [cap gT, cap p0Z] (the table first, as crc32_x86's driver arguments order them).
  Reads: run₂'s first return step and value; the buffer need; the byte count and stub; the least no-RES walk fuel at a layout
  whose live set is this store's 258 cells; and the lookup lemma for `insT`, proved as `Store.lookup_fill` is.
-/
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86GenCS

namespace Brownfield.SCC
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

/-- k cells from p, cell j holding vals[j] (0 past the list), inserted into the empty map. -/
def insT (vals : List Int) (p : Int) : Nat → Finmap (fun _ : Int => Int)
  | 0 => ∅
  | k + 1 => (insT vals p k).insert (p + k) (vals.getD k 0)

theorem lookup_insT (vals : List Int) (p : Int) : ∀ (k : Nat) (a : Int),
    (insT vals p k).lookup a = if p ≤ a ∧ a < p + k then some (vals.getD (a - p).toNat 0) else none
  | 0, a => by
    simp only [insT, Finmap.lookup_empty]
    split_ifs with hc
    · omega
    · rfl
  | k + 1, a => by
    rw [insT]
    by_cases ha : a = p + k
    · subst ha
      rw [Finmap.lookup_insert]
      split_ifs with hc
      · have e : (p + (k : Int) - p).toNat = k := by omega
        rw [e]
      · push_cast at hc; omega
    · rw [Finmap.lookup_insert_of_ne _ ha, lookup_insT vals p k a]
      split_ifs with h₁ h₂ h₂ <;> first | rfl | (push_cast at *; omega)

def gT : Int := 0x0E000000
def σT : Store := ⟨insT tl_crc32_cv_crc_table_init gT 256, Finmap.singleton (β := fun _ : Int => Nat) gT 256⟩
def σCr : Store := σZ ⊎ σT

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def valS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some (.const (.bits _ v)) => s!"bits {v.toNat}"
    | some _ => "eval: not bits"
    | none => "eval: none"
  | _ => "not ret"

def cCr : Config := (instL 0 [.const (.cap gT), .const (.cap p0Z)] (eTy 0 2), σCr ⊎ Store.empty)

def layCr : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x1000FFE0
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
  buf := 0x30000000
  bufN := 64
  cb := 0x40000000
  stubRet := 0x400023
  live := VIRBridge.Live (σCr ⊎ Store.empty) scaleLay

def s0Cr : WSt × WMem := (.run (lower2T Γc (eTy 0 2) []).1
  [scaleLay gT, BitVec.ofNat 64 256, scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σCr ⊎ Store.empty))

def CCr' : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1 base0

end Brownfield.SCC

open Brownfield.SCC VIRC VIRL1 VIRL2 in
#eval ((List.range 3000).find? (fun k => isRet (run₂ k cCr)), valS (run₂ 5000 cCr))

open Brownfield.SCC VIRC VIRL1 VIRL2 Brownfield.S2BT in
#eval (S3.needW (lower2T Γc (eTy 0 2) []).1, (lower2T Γc (eTy 0 2) []).2.map (fun x => S3.needW x.2),
  S3.bytes CCr' (S3.allCode CCr' (lower2T Γc (eTy 0 2) []).2 (lower2T Γc (eTy 0 2) []).1), S3.bytes CCr' (S3.stubHead CCr'))

open Brownfield.SCC VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.WRD in
#eval (List.range 3000).find? (fun k => okRun layCr (lower2T Γc (eTy 0 2) []).2 k s0Cr)

#print axioms Brownfield.SCC.lookup_insT
