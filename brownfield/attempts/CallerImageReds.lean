/-
  Row 1150 (PREDICTIONS-CARES-CALLER-IMAGE): TWO MUTANTS of Brownfield/S2B/CallerImage.lean, each in a namespace of its own, in ONE file (one audit, one wait for the build lock). Written by hand.
  R1: `caller_not_under` with "at or under `AH`" for "under `AH`" (`≤` for `<`), the proof text unchanged. The caller's first instruction is placed AT `AH`.
  R2: the caller placed at 0x2000A0000000, inside the range that the tree's bound leaves to the count's code (from 0x200080000000 to at most 2^30 above it), and the chain to `count_in_img3U` copied with that address.
  Each is PREDICTED RED at one `omega`. A red shows that this proof text does not give the mutant's sentence; it does not show that the sentence is false.
-/
import Brownfield.S2B.CallerImage

namespace Brownfield.S2BCImgR1
open VIRC (W)
open Brownfield.S2BRanH (CRu)
open Brownfield.S2BCImg (AH callerAI callerP caller_bytes)

theorem caller_not_under {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) {a : W} (ha : a.toNat ≤ 0x2000E0000000) : ∀ q ∈ (callerP ilen len).code, q.1 ≠ a := by
  rintro ⟨b, i⟩ hq e
  have hb0 : AH.toNat = 0x2000E0000000 := by decide
  have hb := caller_bytes h len
  have h2 := Brownfield.S2BRanS.asm_at_ge (CRu ilen) AH (callerAI len) (by omega) hq
  have e' : b = a := e
  subst e'
  omega

end Brownfield.S2BCImgR1

namespace Brownfield.S2BCImgR2
open VIRC (W)
open Brownfield.S2BRanH (CRu)
open Brownfield.S2BRanK (PKr)
open Brownfield.S2BCImg (callerAI caller_bytes)

def AL : W := 0x2000A0000000

def callerP (ilen : X86.Op → Nat) (len : Nat) : X86.Program := { code := S3.asm (CRu ilen) AL (callerAI len) }

theorem caller_not_under {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) {a : W} (ha : a.toNat < 0x2000A0000000) : ∀ q ∈ (callerP ilen len).code, q.1 ≠ a := by
  rintro ⟨b, i⟩ hq e
  have hb0 : AL.toNat = 0x2000A0000000 := by decide
  have hb := caller_bytes h len
  have h2 := Brownfield.S2BRanS.asm_at_ge (CRu ilen) AL (callerAI len) (by omega) hq
  have e' : b = a := e
  subst e'
  omega

def img3 (ilen : X86.Op → Nat) (len : Nat) (q : X86.Program) : X86.Program := { code := (callerP ilen len).code ++ q.code }

theorem under_in_img3 {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) (q : X86.Program) {a : W} (ha : a.toNat < 0x2000A0000000) :
    (img3 ilen len q).at? a = q.at? a :=
  Brownfield.S2BImg.at?_app_right (p := callerP ilen len) (l := q.code) (caller_not_under h len ha)

theorem count_in_img3U {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) (len : Nat) : ∀ a i, (PKr ilen).at? a = some i → (img3 ilen len (Brownfield.S2BImg.imgU ilen)).at? a = some i := by
  intro a i hi
  have hr := (Brownfield.S2BRanK.PKr_range ilen h hi).2
  exact (under_in_img3 h len (Brownfield.S2BImg.imgU ilen) (a := a) (by omega)).trans (Brownfield.S2BImg.count_in_imgU ilen a i hi)

end Brownfield.S2BCImgR2
