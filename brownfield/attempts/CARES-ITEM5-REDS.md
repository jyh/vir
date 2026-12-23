# STATUS-vir row 709 step 5, IT6: the two reds, pinned AFTER the green (bf-380) and BEFORE either is built

Written 2026-12-04 by the 166th vir head. Both files were written by tools/mk_cares_item5_reds.py from the green sources at the
commit that records bf-380; each is a copy with ONE line replaced (line numbers kept), and R2 also carries GreenCaresItem5's
`cares_item5`, cut by declaration and appended unchanged after the copy's last line.

| red | file | the one-line diff (from `diff`) | predicted |
|---|---|---|---|
| R1, the bound | attempts/CaresItem5RedBound.lean | GreenCaresP1V1.lean:37 `(hC31 : C < 2 ^ 31)` becomes `(hC31 : C < 2 ^ 31 + 1)` | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 65** (block 14's `mopR` step: `have h31 : C < 2147483648 := hC31` no longer typechecks, so the fit `c + 1 < 2^31` cannot be shown). c19V clean. |
| R2, the spec | attempts/CaresItem5RedSpec.lean | GreenCaresP1V2.lean:313 the return `retC (enc …)` becomes `retC (encW …)` (D4 dropped); lines 324–342 are `cares_item5` appended | `saltbuild EXIT=1`, **EXACTLY TWO errors: line 318** (cares_p1_value's `exact jC H rfl rfl`: H carries enc's return) **and line 339** (cares_item5's first component: the mutated claim no longer gives p2's post). |

Errors are counted in both orders (`:N:M: error` and `^error: …:N:M:`), beside the EXIT line. A red elsewhere than pinned, or a
different count, scores IT6 FALSE as written.
