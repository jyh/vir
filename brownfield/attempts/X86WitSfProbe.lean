/-
  STATUS-vir row 744, a MEASUREMENT before the pin (no object yet): sum_copy's typed frame-cap instance at n = 2 on the store
  "a" (X86WitZv's σZ, the src region, L = 2) ⊎ a 16-cell zero buffer at 0x0D000000, for the plain term (eTyF) and the
  hardened one (eTySfj). Reads: the step at which run₂ first returns, and the returned value; the word run's buffer need
  (main and table); the no-RES walk at a four-argument layout; and whether a bounded `∀ i < 16` fact over the buffer's cells
  closes by `decide` (the object's form depends on it). Each #eval prints a reading; a failed `decide` is a reading too.
-/
import Brownfield.S2B.X86Sf
import Brownfield.S2B.X86Sfj
import Brownfield.S2B.X86WitZv
import Brownfield.S2B.WRunOk

namespace Brownfield.SCP
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def pbP : Int := 0x0D000000
def σBP : Store := ⟨Store.fill ∅ pbP 0 16, Finmap.singleton (β := fun _ : Int => Nat) pbP 16⟩
def σP : Store := σZ ⊎ σBP

def cP : Config := (instL 0 [.const (.cap pbP), .const (.cap p0Z)] (eTyF 2), σP ⊎ Store.empty)
def cPj : Config := (instL 0 [.const (.cap pbP), .const (.cap p0Z)] (eTySfj 2), σP ⊎ Store.empty)

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def valNat (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some (.const (.bits _ v)) => s!"bits {v.toNat}"
    | some _ => "eval: not bits"
    | none => "eval: none"
  | _ => "not ret"

def layP : S3.Lay3 where
  envLo := 0x10000000
  envTop := 0x10010000
  env0 := 0x1000FFE0
  stkLo := 0x20000000
  rsp0 := 0x20010000
  ret0 := 0x500000
  buf := 0x30000000
  bufN := 256
  cb := 0x40000000
  stubRet := 0x400023
  live := VIRBridge.Live (σP ⊎ Store.empty) scaleLay

def s0P : WSt × WMem := (.run (lower2T Γf (eTyF 2) []).1
  [scaleLay pbP, BitVec.ofNat 64 16, scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σP ⊎ Store.empty))
def s0Pj : WSt × WMem := (.run (lower2T Γsfj (eTySfj 2) []).1
  [scaleLay pbP, BitVec.ofNat 64 16, scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σP ⊎ Store.empty))

def memP : X86.Mem :=
  (X86.Mem.empty.writeN (scaleLay pbP) (scaleMem σP (scaleLay pbP)) 8).writeN (scaleLay pbP + 8)
    (scaleMem σP (scaleLay pbP + 8)) 8

end Brownfield.SCP

open Brownfield.SCP VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.WRD in
#eval ((List.range 400).find? (fun k => isRet (run₂ k cP)), valNat (run₂ 1000 cP),
  (List.range 400).find? (fun k => isRet (run₂ k cPj)), valNat (run₂ 1000 cPj))

open Brownfield.SCP VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (S3.needW (lower2T Γf (eTyF 2) []).1, (lower2T Γf (eTyF 2) []).2.map (fun x => S3.needW x.2),
  S3.needW (lower2T Γsfj (eTySfj 2) []).1, (lower2T Γsfj (eTySfj 2) []).2.map (fun x => S3.needW x.2))

open Brownfield.SCP VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.WRD in
#eval (okRun layP (lower2T Γf (eTyF 2) []).2 2000 s0P, okRun layP (lower2T Γsfj (eTySfj 2) []).2 2000 s0Pj,
  (List.range 400).find? (fun k => okRun layP (lower2T Γf (eTyF 2) []).2 k s0P),
  (List.range 400).find? (fun k => okRun layP (lower2T Γsfj (eTySfj 2) []).2 k s0Pj))

open Brownfield.SCP VIRC VIRL1 VIRL2 in
theorem tB : ∀ i, i < 16 → (VIRC.cellAddr (scaleLay pbP) (BitVec.ofNat 64 i)).toNat = 0x68000000 + 8 * i := by decide

open Brownfield.SCP VIRC VIRL1 VIRL2 in
theorem tBk : ∀ i, i < 16 → (VIRC.cellAddr (scaleLay pbP) (BitVec.ofNat 64 i)).toNat = 0x68000000 + 8 * i := by
  decide +kernel

open Brownfield.SCP VIRC VIRL1 VIRL2 in
theorem tR : ∀ i, i < 2 → memP.readN (VIRC.cellAddr (scaleLay pbP) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σP ⊎ Store.empty) (VIRC.cellAddr (scaleLay pbP) (BitVec.ofNat 64 i)) := by decide

open Brownfield.SCP VIRC VIRL1 VIRL2 in
theorem tRk : ∀ i, i < 2 → memP.readN (VIRC.cellAddr (scaleLay pbP) (BitVec.ofNat 64 i)) 8 =
    scaleMem (σP ⊎ Store.empty) (VIRC.cellAddr (scaleLay pbP) (BitVec.ofNat 64 i)) := by decide +kernel
