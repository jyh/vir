/- Row 696 (O95, s3): the nine ModRep roots read at the OTHER widths, lifting ADDENDUM 1's last limit (probes/ZxWit.lean
   reads each at 8 and 64 only). Each is applied at 16 and 32, x86's other operand widths, at values where the operation at
   that width WRAPS, and at 0, the lower end its premise `n ≤ 64` admits (BitVec 0 holds only 0#0; zxW 0 masks every bit).
   For add, sub, mul, neg and not, a decided fact at 16 and 32 shows the zero-extension is what the conclusion needs: without
   `zxW` the two sides differ. At 0 only `not` differs (the 64-bit complement of 0 is all ones; the 0-bit one is 0#0). -/
import S3.ModRep

namespace S3.W696
open S3

theorem w2_zx_rep : zxW 16 (rep (60000#16)) = rep (60000#16) ∧ zxW 32 (rep (4000000000#32)) = rep (4000000000#32) ∧
    zxW 0 (rep (0#0)) = rep (0#0) :=
  ⟨zx_rep (by decide) _, zx_rep (by decide) _, zx_rep (by decide) _⟩

/-- 60000 + 10000 at 16 bits and 4000000000 + 1000000000 at 32 bits, both past the width. -/
theorem w2_zx_add : zxW 16 (rep (60000#16) + rep (10000#16)) = rep (60000#16 + 10000#16) ∧
    rep (60000#16) + rep (10000#16) ≠ rep (60000#16 + 10000#16) ∧
    zxW 32 (rep (4000000000#32) + rep (1000000000#32)) = rep (4000000000#32 + 1000000000#32) ∧
    rep (4000000000#32) + rep (1000000000#32) ≠ rep (4000000000#32 + 1000000000#32) ∧
    zxW 0 (rep (0#0) + rep (0#0)) = rep (0#0 + 0#0) :=
  ⟨zx_add (by decide) _ _, by decide, zx_add (by decide) _ _, by decide, zx_add (by decide) _ _⟩

/-- 3 − 5 at 16 and at 32 bits. -/
theorem w2_zx_sub : zxW 16 (rep (3#16) - rep (5#16)) = rep (3#16 - 5#16) ∧ rep (3#16) - rep (5#16) ≠ rep (3#16 - 5#16) ∧
    zxW 32 (rep (3#32) - rep (5#32)) = rep (3#32 - 5#32) ∧ rep (3#32) - rep (5#32) ≠ rep (3#32 - 5#32) ∧
    zxW 0 (rep (0#0) - rep (0#0)) = rep (0#0 - 0#0) :=
  ⟨zx_sub (by decide) _ _, by decide, zx_sub (by decide) _ _, by decide, zx_sub (by decide) _ _⟩

/-- 300 · 300 at 16 bits and 100000 · 100000 at 32 bits, both past the width. -/
theorem w2_zx_mul : zxW 16 (rep (300#16) * rep (300#16)) = rep (300#16 * 300#16) ∧
    rep (300#16) * rep (300#16) ≠ rep (300#16 * 300#16) ∧
    zxW 32 (rep (100000#32) * rep (100000#32)) = rep (100000#32 * 100000#32) ∧
    rep (100000#32) * rep (100000#32) ≠ rep (100000#32 * 100000#32) ∧
    zxW 0 (rep (0#0) * rep (0#0)) = rep (0#0 * 0#0) :=
  ⟨zx_mul (by decide) _ _, by decide, zx_mul (by decide) _ _, by decide, zx_mul (by decide) _ _⟩

theorem w2_zx_and : zxW 16 (rep (0xF0F0#16) &&& rep (0x0FF0#16)) = rep (0xF0F0#16 &&& 0x0FF0#16) ∧
    zxW 32 (rep (0xF0F0F0F0#32) &&& rep (0x0FF00FF0#32)) = rep (0xF0F0F0F0#32 &&& 0x0FF00FF0#32) ∧
    zxW 0 (rep (0#0) &&& rep (0#0)) = rep (0#0 &&& 0#0) :=
  ⟨zx_and (by decide) _ _, zx_and (by decide) _ _, zx_and (by decide) _ _⟩

theorem w2_zx_or : zxW 16 (rep (0xF0F0#16) ||| rep (0x0FF0#16)) = rep (0xF0F0#16 ||| 0x0FF0#16) ∧
    zxW 32 (rep (0xF0F0F0F0#32) ||| rep (0x0FF00FF0#32)) = rep (0xF0F0F0F0#32 ||| 0x0FF00FF0#32) ∧
    zxW 0 (rep (0#0) ||| rep (0#0)) = rep (0#0 ||| 0#0) :=
  ⟨zx_or (by decide) _ _, zx_or (by decide) _ _, zx_or (by decide) _ _⟩

theorem w2_zx_xor : zxW 16 (rep (0xF0F0#16) ^^^ rep (0x0FF0#16)) = rep (0xF0F0#16 ^^^ 0x0FF0#16) ∧
    zxW 32 (rep (0xF0F0F0F0#32) ^^^ rep (0x0FF00FF0#32)) = rep (0xF0F0F0F0#32 ^^^ 0x0FF00FF0#32) ∧
    zxW 0 (rep (0#0) ^^^ rep (0#0)) = rep (0#0 ^^^ 0#0) :=
  ⟨zx_xor (by decide) _ _, zx_xor (by decide) _ _, zx_xor (by decide) _ _⟩

/-- −5 at 16 and at 32 bits. -/
theorem w2_zx_neg : zxW 16 (-rep (5#16)) = rep (-(5#16)) ∧ -rep (5#16) ≠ rep (-(5#16)) ∧
    zxW 32 (-rep (5#32)) = rep (-(5#32)) ∧ -rep (5#32) ≠ rep (-(5#32)) ∧
    zxW 0 (-rep (0#0)) = rep (-(0#0)) :=
  ⟨zx_neg (by decide) _, by decide, zx_neg (by decide) _, by decide, zx_neg (by decide) _⟩

/-- ¬5 at 16 and at 32 bits, and ¬0 at 0 bits: the 64-bit complement of 0 is all ones, so zxW is load-bearing even at 0. -/
theorem w2_zx_not : zxW 16 (~~~rep (5#16)) = rep (~~~(5#16)) ∧ ~~~rep (5#16) ≠ rep (~~~(5#16)) ∧
    zxW 32 (~~~rep (5#32)) = rep (~~~(5#32)) ∧ ~~~rep (5#32) ≠ rep (~~~(5#32)) ∧
    zxW 0 (~~~rep (0#0)) = rep (~~~(0#0)) ∧ ~~~rep (0#0) ≠ rep (~~~(0#0)) :=
  ⟨zx_not (by decide) _, by decide, zx_not (by decide) _, by decide, zx_not (by decide) _, by decide⟩

end S3.W696

#print axioms S3.W696.w2_zx_rep
#print axioms S3.W696.w2_zx_add
#print axioms S3.W696.w2_zx_sub
#print axioms S3.W696.w2_zx_mul
#print axioms S3.W696.w2_zx_and
#print axioms S3.W696.w2_zx_or
#print axioms S3.W696.w2_zx_xor
#print axioms S3.W696.w2_zx_neg
#print axioms S3.W696.w2_zx_not
