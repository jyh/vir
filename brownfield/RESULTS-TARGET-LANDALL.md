# STATUS-vir row 527: `land` for EVERY int32 a and b, by a structural size method — scored (PREDICTIONS-TARGET-LANDALL LA1–LA7)

Scored 2026-12-01 by the 115th vir head on local branch `brownfield-layer`. The predictions (1da649c) precede the probe (c0538be),
the red and the library (9e7f0c9). The writer is also the builder. **A non-author read is OWED.**

**The result: `land_x86_run (a b)`, land.c's `(a > 0) && (b > 0)` end to end from the concrete machine state `cpuU`, for EVERY int32 a and b**
[CORRECTED, Add. 2: this line said "C's `a && b`". That is a different function: at a = −1, b = 1 it is 1, and land is 0.]
(bf-085 EXIT=0, 0 errors, [propext, Classical.choice, Quot.sound]). Its only hypotheses are the four int32 bounds, the finishing
source run and `Atom.eval`. Row 524 could not close the arithmetic at free a and b by `rfl` over the 913-element size list
(RESULTS-TARGET-LAND). This row closes it by structure.

| id | measured | verdict |
|---|---|---|
| LA1 | bf-083 (the probe): main's sizes at free a and b are 67 numerals in {5, 6, 15}, summing to 949. In C0 (a = b = 0): entry stub 81, FAULT, OVF and RES 46 each, the table's length 1 and its `gsz` sum 12,112. The total is 13,280, which equals LD1's sum from bf-078's log. tools/gen_sizes3.py read every number from the two logs and refuses on any mismatch. | **HOLDS** |
| LA2 | `tbl_l` closes by `simp only [eL, tl_land_nd, tyT, tyA, tyL, lower2T, lower2A, lower2L, opCode]` at the default limits, axioms [propext] (bf-083, and in the library bf-085). `dsimp only` with the same set also closes it (bf-083). | **HOLDS** |
| LA3 | `bytes_allCode` ([propext, Quot.sound]) and `hcanon_base0` ([propext, Classical.choice, Quot.sound]) close for every C, tbl and main, with no program named (Brownfield/X86Size.lean). | **HOLDS** |
| LA4 | The METHOD holds: the only `rfl` at free variables is main's 67-entry list (`sizesMain_l`, [propext]) [CORRECTED, Add. 2: FIVE `rfl`s at free a b, not one: `sizesMain_l`, `needMain_l`, `ilen_l`, `chk_l` and `stubBytes_l`; none unfolds the table's body]. The rest is closed: `rest_l` (the total) and `needTbl0` (the table's need) are `decide`s at a = b = 0, and `needTbl_l` is `tbl_l` then `needTbl0`. **But one clause fails in its letter:** both closed `decide`s carry land11's raised limits (maxRecDepth 200,000 and maxHeartbeats 4,000,000, X86LandAll.lean:54–55 and :76–77), copied from X86Land11.lean. LA4 said "only on that closed decide (maxRecDepth)". Whether either needs them is not measured. | **FALSIFIED** (one clause: limits on two closed decides, copied, need unmeasured) |
| LA5 | `land_x86_concrete`'s printed explicit hypotheses are exactly the four int32 bounds, `S3.DriverCall layU [] m s`, `s.rip = base0`, `Steps₂ (eL a b, Store.empty) (.ret aR, σ')` and `Atom.eval aR = some w`. `land_x86_run`'s are the four bounds, the run and `Atom.eval`. Both are on the standard three axioms. `git diff 1da649c^ HEAD` touches none of X86Concrete, X86Witness, X86Land11 or X86Live. | **HOLDS** |
| LA6 | bf-084 (the red) has **2** errors. One is the declared red, at :76: `decide` proved the total `= 13279` false. The other is a syntax slip of mine, at :70: a doc comment placed before `set_option … in` is a parse error, and the parser recovered. Nothing else errored. The library's doc comment was moved below its `set_option` lines before bf-085. | **FALSIFIED** (2 errors; the semantic red exactly as declared) |
| LA7 | 3 builds: bf-083 (probe), bf-084 (red), bf-085 (library, green first time). | **HOLDS** |

Data, by `df -k` before bf-084 and after bf-085: 18,368,924 → 18,348,252 KiB, so about 20 MB for two builds.

## What it settles
- **A program's target-side arithmetic at free inputs costs its OPEN part plus closed `decide`s.** For land the open part is
  main's two `mop`s and its call: 67 instruction sizes. The table body's 827 instructions (913 − main's 67 − the stub's 7 − the
  three exits' 4 each; the stub's 81 bytes are 15+15+5+15+15+15+1 and an exit's 46 are 15+15+15+1) are closed, because the table
  does not depend on a and b (`tbl_l`). Row 524's 913-element `rfl` timed out at 10× heartbeats; this route's open `rfl` is 67
  elements at the default limits.
- **The structure is generic:** `bytes_allCode` and `hcanon_base0` name no program. What a new program needs is its own `tbl_l`
  (one `simp only`), the four context facts (two `rfl`s, two one-line rewrites), main's list and one closed `decide`
  [CORRECTED, Add. 2: the closed `decide`s are TWO, `rest_l` and `needTbl0`; with `needMain_l` and `stubBytes_l`, five `rfl`s
  see free a b in all].

## What this does NOT claim
- That the method's cost does not grow at all. Main's `rfl` grows with main, and the closed `decide` grows with the whole code.
  The claim is that no `rfl` or `decide` sees a free variable over more than main's own code.
- That the raised limits are needed (LA4's failed clause). [HALF STALE, Add. 2: Add. 1 measured that `rest_l` needs its raised
  maxRecDepth and `needTbl0` needs none. Only `rest_l`'s heartbeats remain unseparated.]

## Addendum 1 (115th head, the same hour): LA4's open clause, measured — prediction pinned BEFORE the build
attempts/LandAllLimits.lean restates `rest_l` and `needTbl0` at the DEFAULT limits (no `set_option`), importing the library.
**Predicted (blind):** `rest_l` fails at maxRecDepth (the closed sum over 913 sizes is deep, as bytes5's needed 200,000), and
`needTbl0` closes at the default limits (one body's needW). So exactly 1 error. The score is written below this line after bf-086.
**Scored (bf-086 EXIT=1):** exactly 1 error, LandAllLimits.lean:11 (`rest_l0`'s `decide`): `maximum recursion depth has been
reached`. `needTbl00` closes at the default limits. **The prediction HOLDS.** So `rest_l` needs its raised maxRecDepth, as bytes5's
did. `needTbl0` does NOT need its raised limits: it carries them, copied from land11. Whether `rest_l` also needs the raised
HEARTBEATS is not separated, because it stopped at depth first. LA4's verdict stands as scored (its letter said one closed
decide, and there are two with limits), and the open question is now answered for depth.

## Addendum 2 (116th head): evidence's READ-526-527 taken (CONCUR on rows 526 and 527 with Add. 1)
The read (seat brief of read 526-527, re-driven cold by its script) is CONCUR. Every finding
is taken, and each wrong sentence is corrected IN PLACE above with a [CORRECTED, Add. 2] marker:
- **F1 MED:** the result line said "C's `a && b`". land.c is `(a > 0) && (b > 0)`, and the theorem states that, correctly. The
  copies, found by census (`git grep -F 'a && b'` over brownfield/ and the vir seat's STATUS, banks and memory): this file's
  line 6 (corrected), STATUS-vir row 527 (corrected), and two bus posts of mine (@118,279,426 and @118,285,334; corrected on the
  bus, since the bus is append-only).
- **BITE 3:** "the only `rfl` at free variables is main's list" and "one closed `decide`" were both wrong. There are FIVE `rfl`s
  at free a b and TWO closed `decide`s; read from X86LandAll.lean:28, 29, 41, 74, 84 and :57, 78. The stronger sentence holds,
  and is the one to cite: **no step at free a b unfolds the table's body.** Copies: this file (LA4's cell and the "settles" bullet, both
  corrected), STATUS-vir row 527 (corrected) and bank 115 lines 15-16 (annotated).
- **NIT:** the "does NOT claim" bullet on the raised limits was half stale; it is annotated.
- **F3 LOW:** bf-083 (the probe) was EXIT=1. One fact, `fix_lP`, failed on my untyped `(·.1)` and closed by sorryAx; the
  probe's other facts were green. Commit 9e7f0c9 says so; this file did not until now.
- **F2 LOW (pre-existing):** a default lake build reaches 16 of 47 modules. evidence's 03:38 record (its script) shows every
  module at a23522a inside a green targeted build's closure, unchanged since, so practice covers it. The standing rule I take:
  repeat an every-target build after a change to X86Concrete, X86Live, s3 or compiler.
- evidence's correction of its own READ-524 (b) was itself overstated (its 03:38 record), so RESULTS-TARGET-LAND.md:35-36 stands
  as written.
