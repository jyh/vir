/- Row 686 (O95, s3): CLOSED witnesses for the nine ModRep roots that the RESULTS-12..18 zero-check found applied nowhere
   (compiler/HEADLINE-APPS-RESULTS-2026-12-03.md): `zx_rep`, `zx_add`, `zx_sub`, `zx_mul`, `zx_and`, `zx_or`, `zx_xor`, `zx_neg`,
   `zx_not`. Each is applied at width 8, at values where the 8-bit operation WRAPS (or where the 64-bit operation sets high
   bits), and at width 64, the machine width. For the five that wrap, a decided fact shows the zero-extension is what the
   conclusion needs: without `zxW` the two sides differ. -/
import S3.ModRep

namespace S3.W686
open S3

theorem w_zx_rep : zxW 8 (rep (200#8)) = rep (200#8) ∧ zxW 64 (rep (7#64)) = rep (7#64) :=
  ⟨zx_rep (by decide) _, zx_rep (by decide) _⟩

/-- 200 + 100 wraps at 8 bits (to 44); the 64-bit sum is 300. -/
theorem w_zx_add : zxW 8 (rep (200#8) + rep (100#8)) = rep (200#8 + 100#8) ∧
    rep (200#8) + rep (100#8) ≠ rep (200#8 + 100#8) ∧
    zxW 64 (rep (200#64) + rep (100#64)) = rep (200#64 + 100#64) :=
  ⟨zx_add (by decide) _ _, by decide, zx_add (by decide) _ _⟩

/-- 3 − 5 wraps at 8 bits (to 254); the 64-bit difference sets every high bit. -/
theorem w_zx_sub : zxW 8 (rep (3#8) - rep (5#8)) = rep (3#8 - 5#8) ∧ rep (3#8) - rep (5#8) ≠ rep (3#8 - 5#8) ∧
    zxW 64 (rep (3#64) - rep (5#64)) = rep (3#64 - 5#64) :=
  ⟨zx_sub (by decide) _ _, by decide, zx_sub (by decide) _ _⟩

/-- 20 · 13 wraps at 8 bits (260 to 4). -/
theorem w_zx_mul : zxW 8 (rep (20#8) * rep (13#8)) = rep (20#8 * 13#8) ∧ rep (20#8) * rep (13#8) ≠ rep (20#8 * 13#8) ∧
    zxW 64 (rep (20#64) * rep (13#64)) = rep (20#64 * 13#64) :=
  ⟨zx_mul (by decide) _ _, by decide, zx_mul (by decide) _ _⟩

theorem w_zx_and : zxW 8 (rep (200#8) &&& rep (100#8)) = rep (200#8 &&& 100#8) ∧
    zxW 64 (rep (200#64) &&& rep (100#64)) = rep (200#64 &&& 100#64) :=
  ⟨zx_and (by decide) _ _, zx_and (by decide) _ _⟩

theorem w_zx_or : zxW 8 (rep (200#8) ||| rep (100#8)) = rep (200#8 ||| 100#8) ∧
    zxW 64 (rep (200#64) ||| rep (100#64)) = rep (200#64 ||| 100#64) :=
  ⟨zx_or (by decide) _ _, zx_or (by decide) _ _⟩

theorem w_zx_xor : zxW 8 (rep (200#8) ^^^ rep (100#8)) = rep (200#8 ^^^ 100#8) ∧
    zxW 64 (rep (200#64) ^^^ rep (100#64)) = rep (200#64 ^^^ 100#64) :=
  ⟨zx_xor (by decide) _ _, zx_xor (by decide) _ _⟩

/-- −5 at 8 bits is 251; the 64-bit negation sets every high bit. -/
theorem w_zx_neg : zxW 8 (-rep (5#8)) = rep (-(5#8)) ∧ -rep (5#8) ≠ rep (-(5#8)) ∧
    zxW 64 (-rep (5#64)) = rep (-(5#64)) :=
  ⟨zx_neg (by decide) _, by decide, zx_neg (by decide) _⟩

/-- ¬5 at 8 bits is 250; the 64-bit complement sets every high bit. -/
theorem w_zx_not : zxW 8 (~~~rep (5#8)) = rep (~~~(5#8)) ∧ ~~~rep (5#8) ≠ rep (~~~(5#8)) ∧
    zxW 64 (~~~rep (5#64)) = rep (~~~(5#64)) :=
  ⟨zx_not (by decide) _, by decide, zx_not (by decide) _⟩

end S3.W686

#print axioms S3.W686.w_zx_rep
#print axioms S3.W686.w_zx_add
#print axioms S3.W686.w_zx_sub
#print axioms S3.W686.w_zx_mul
#print axioms S3.W686.w_zx_and
#print axioms S3.W686.w_zx_or
#print axioms S3.W686.w_zx_xor
#print axioms S3.W686.w_zx_neg
#print axioms S3.W686.w_zx_not
