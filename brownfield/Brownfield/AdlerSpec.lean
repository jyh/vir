/-
  STATUS-vir row 534 stage 1 (PREDICTIONS-ADLER-VALUE-1 VA1): the Adler-32 SPEC, from zlib's definition (RFC 1950 §8), written
  WITHOUT reading T's term. For a running checksum with halves a0 (low 16 bits) and b0 (the next 16), over n bytes d_i:
    A = a0 + Σ_{i<n} d_i,   B = b0 + Σ_{j<n} (a0 + Σ_{i≤j} d_i),   result = (B mod 65521) · 65536 + (A mod 65521).
  The packing is arithmetic, not the C's `adler | (sum2 << 16)`; StepperV's `pack16` is the bridge. A cell holds an Int and the
  C reads its low byte (`Bytef`), so d_i = `byteN (f (p + i))`.
-/
namespace Brownfield

/-- A cell's low byte, as a `Bytef` load reads it. -/
def byteN (x : Int) : Nat := (BitVec.ofInt 8 x).toNat

theorem byteN_lt (x : Int) : byteN x < 256 := (BitVec.ofInt 8 x).isLt

/-- Σ_{i<n} d_i over the cells from p. -/
def sumA (f : Int → Int) (p : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => sumA f p n + byteN (f (p + n))

/-- Σ_{j<n} (a0 + Σ_{i≤j} d_i). -/
def sumB (a0 : Nat) (f : Int → Int) (p : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => sumB a0 f p n + (a0 + sumA f p (n + 1))

/-- The two halves of a 64-bit running checksum, as the C masks them. -/
def half0 (av : Nat) : Nat := av % 65536
def half1 (av : Nat) : Nat := av / 65536 % 65536

def adA (av : Nat) (f : Int → Int) (p : Int) (n : Nat) : Nat := half0 av + sumA f p n
def adB (av : Nat) (f : Int → Int) (p : Int) (n : Nat) : Nat := half1 av + sumB (half0 av) f p n

/-- Adler-32 of n cells from p, continuing from the running checksum av. -/
def adlerVal (av : Nat) (f : Int → Int) (p : Int) (n : Nat) : Nat :=
  adB av f p n % 65521 * 65536 + adA av f p n % 65521

theorem adA_one (av : Nat) (f : Int → Int) (p : Int) : adA av f p 1 = av % 65536 + byteN (f p) := by
  simp [adA, half0, sumA]

theorem adB_one (av : Nat) (f : Int → Int) (p : Int) :
    adB av f p 1 = av / 65536 % 65536 + (av % 65536 + byteN (f p)) := by
  simp [adB, half0, half1, sumB, sumA]

/-! VA1: the spec against the NATIVE C (controls/adler-value-1/: main_adler.c + object-ADLER/adler32_z.c, clang -O0). Each number
  below is transcribed from that run's out.txt, line by line. -/

/-- The 9 bytes of "Wikipedia" as cells 0..8 (in.txt line 1). -/
def wikiCells (i : Int) : Int := ([87, 105, 107, 105, 112, 101, 100, 105, 97] : List Int).getD i.toNat 0

/-- (i) out.txt line 1. -/
example : adlerVal 1 wikiCells 0 9 = 300286872 := by decide
/-- (ii) out.txt line 2: Add. 1's red (b0 = 65535 is not a valid half). The C and the spec DIFFER. -/
example : adlerVal 4294967280 (fun _ => 0) 0 1 ≠ 4294901744 := by decide
/-- (iii) out.txt line 3: a0 = 65535 (invalid), b0 = 0. -/
example : adlerVal 65535 (fun _ => 255) 0 1 = 17629453 := by decide
/-- (iv) out.txt line 4: a0 = b0 = 65520. -/
example : adlerVal 4293984240 (fun _ => 255) 0 1 = 16580862 := by decide

end Brownfield
