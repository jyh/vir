# RESULTS — STATUS-vir row 748, adler32_z's stage 4a: the HARDENED adler through the x86 edge (pinned 8475c23)

Scored by the 179th vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_adler_cvj_s4.py (8475c23); the
object, bf-630's log, ADDENDUM 1 and the red (237043e); bf-631 (the red, foreground).

**zlib's adler32_z, translated with a read of a non-byte cell faulting, reaches x86 with its value:** `S2BX.adler_x86j` is
`adler_x86` plus ONE premise, `hbyte`, by the same single application of G and the same one rewrite, on the three axioms.

| id | measured | verdict |
|---|---|---|
| HC1 | X86Avj is the dry run byte for byte (`cmp` 0). | **HOLDS** |
| HC2 | bf-630: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the file; `avj_noFaultP` and `adler_x86j` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HC3 | `avj_noFaultP` (88 → 126 tokens) and `adler_x86j` (609 → 647) = the plain statements under the renames with EXACTLY the `hbyte` binder added (scratch stmt_diff3.py, the plain renamed by the generators' own WHOLE/RULES). | **HOLDS** |
| HC4 | bf-631 (audit, `hbyte` dropped from line 80's `avj_value_typed` application): `saltbuild EXIT=1`, the placed error at **:80:35** exactly (`Application type mismatch`, the `len` in `hbyte`'s slot), **and a SECOND, :72:68 `unsolved goals`** (the proof's `by`); `adler_x86j` reads `sorryAx`, `avj_noFaultP` does not. "ONE error" is **FALSE as worded**. | **FALSE as worded** |
| HC5 | 2 logs (bf-630, bf-631) against the bound 3. `git diff --name-only --diff-filter=MDR 8475c23^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 3: the new tool, X86Avj and the red file). | **HOLDS** |

**4 of 5 HOLD; HC4 FALSE as worded (its site held).**

## What it says, and what it does not
- HC4's miss is the red's PLACEMENT, not the object: row 746's stage-4a red dropped its argument inside an `obtain … :=` (one
  error, bf-619); this one sits inside `rw [(…).1] at h`, where the argument's error is logged and recovered and the proof then
  ends with its goal open, so the `by` adds `unsolved goals`. The rule for the next pin: a dropped argument inside a `rw` term
  costs TWO errors (the argument, and `unsolved goals` at the enclosing `by`); inside `obtain`/`exact`/`refine` it costs one.
- The red still shows the premise is load-bearing: without `hbyte`, the value rewrite cannot be formed.
- adler's witness (a hardened twin of X86WitAd), its main side and the hardened headline list are not done. 9 logs so far
  (bf-623 … bf-631) against the row's 10–21.
