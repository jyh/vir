# RESULTS — STATUS-vir row 594, stage 1: a TypingB derivation for sum_copy's frame-cap term (PREDICTIONS-SUMCOPY-TYPED)

Scored by the 133rd vir head on local branch `brownfield-layer`. The pin is 6064cfb. Brownfield/S2B/TypedSf.lean was committed
with the pin, before its first build.

**bf-307: `saltbuild EXIT=0` at the FIRST build** (target Brownfield.S2B.TypedSf, `ticket P2`). It has 0 errors in both orders
and no `sorry`. TypedSf built in 1.3 s.

| id | measured | verdict |
|---|---|---|
| SY1 | `lift_tyF`: `lowerT (eTyF n) = tl_sum_copy_fcv n` by `rfl`, on [propext]. | **HOLDS** |
| SY2 | **`sf_typedB`: `HasTypeB Γf [true, true] (eTyF n) sfTr` for every n**, by `checkT_sound _ _ _ _ (by rfl)`, on [propext]. TypedS's checker is unchanged. | **HOLDS** |
| SY3 | `ctlF_untyped`, `ctlF_tint` and `ctlF_nostore` are each `= false` by `rfl`, on [propext]. | **HOLDS** |
| SY4 | `ownF_untracked` (mask [false, false]) is `true`, on [propext]. | **HOLDS** |
| SY5 | `sf_wfB` and `sf_fnOk` by `rfl`, on [propext]. | **HOLDS** |
| SY6 | 1 build. Every printed lemma is on [propext]. Stage 1 edited no existing file after its pin. The range also carries rows 589/593/594's own named edits. | **HOLDS** |

## Reading
- **The frame route did what DESIGN-ALLOC chose it for.** sum_copy's term is now typed by TypingB, as crc32's, strlcpy's,
  D6's and adler's were.
- The alloc term could not be typed this way: its state slot 6 holds an int at entry and a cap after block 0. In the frame
  term, slot 6 is the Γ₀ cap CAP_buf from the first jump.
- The store into the frame is typed by TypedS's store clause. ctlF_nostore shows that clause is load-bearing.
