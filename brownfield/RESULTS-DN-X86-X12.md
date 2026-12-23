# RESULTS-DN-X86-X12 — STATUS-vir row 851, stages X1 and X2: musl v1.1.2 `__dn_expand` at x86, its VALUE and its OUTPUT

Scored 2026-12-07 by the 218th vir head against PREDICTIONS-DN-X86-X12 as pinned (79797339). Four logs of record: bf-975 and
bf-977 green, bf-976 and bf-978 red. They follow one declared probe, bf-974. **All seven predictions HOLD.**

**ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within its length.

## Verdict
- **`dn_x86j_value`** (S2B/X86Dn.lean): take any terminating source run of musl v1.1.2 `__dn_expand`'s hardened term, as the
  typed instance S2B compiles. At some x86 step count it is matched either by a resource exit, or by an x86 state R3-related to a
  word run that ends `done` with words VRel-related to DnClaim's value, `bits 32` of `(DNS.dnSpec (msgOf base fb en) en src
  space).1`.
- **`dn_x86j_out`** (S2B/X86OutDn.lean): the same, through `G_mem`. In the done branch, the CPU's 8-byte word at every cell of
  the two regions is what DnClaim's post states:
  - `dest` holds the spec's output cells over its old contents (`dnPut dest (DNS.dnSpec …).2 gd`);
  - `base` is unchanged.
- **The hypotheses:** DnClaim's (B1, SpaceOK, MsgLen, Bytes over the two regions); the loader's facts; the code-size facts
  `hbytes`, `hNm` and `hNt`. **No parameter-range premise:** `dn_ranges` derives `dn_ok2`'s three `inRange`s from B1, MsgLen and
  SpaceOK (the c-ares whole's X1 carried five as premises).
- Stage 3's input is row 850's `dn_srcInRange_typed`, its two length bounds read off `Placed`.
- **`dn_compile` (S2B/SrcDnT.lean, regenerated) is stronger by two premises:** it no longer takes SpaceOK or `Lbase ≤ 2^60`
  (RESULTS-DN-X86-S3D ADDENDUM 1); both length bounds come from its own `Placed σ`.
- These are musl's first x86 theorems. Each took ONE application of G (or G_mem); both built at the first try (bf-974's probe,
  then each build of record).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| G1 | bf-975 `Brownfield.S2B.SrcDnT Brownfield.S2B.X86Dn`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; X86Dn built in 1.2 s. `dn_ranges` on `[propext, Quot.sound]`; `dn_noFaultPV` and `dn_x86j_value` each on `[propext, Classical.choice, Quot.sound]`; SrcDnT REPLAYED (built green at bf-974), its three lines each on the three. `STMT-ID S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.dn_x86j_value: IDENTICAL (the allowance fired 1 time(s))` | **HOLDS** |
| G2 | bf-976 `attempts/X86DnRed.lean`, after bf-975: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **44:38**, "Application type mismatch" (the swapped environment) | **HOLDS** |
| H1 | bf-977 `Brownfield.S2B.X86OutDn`, after bf-975: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; module 1.4 s. `dn_x86j_out` on `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| H2 | bf-978 `attempts/X86OutDnRed.lean`, after bf-977: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **63:57**, "Application type mismatch" at dest's `readback_cell` | **HOLDS** |
| X3 | 5 logs for row 851: bf-974 (the probe), then bf-975 … bf-978. PRICE §3 priced X1/X2 at 4–8 (W's actual 5) | **HOLDS** |
| X4 | `git diff --name-only --diff-filter=MDR 79797339^..HEAD`: exactly `tools/mk_dn_s3d.py`, `Brownfield/S2B/SrcDnT.lean`, `attempts/SrcDnTRed.lean` (control: `--diff-filter=A` lists 12 added files); nothing modified after the pin (measured before this file's commit) | **HOLDS** |
| X5 | A fresh regeneration into scratch after the builds: the four X files (`mk_dn_x86.py`), SrcDnT.lean and SrcDnTRed.lean (`mk_dn_s3d.py`, the red printing `RED-SITE 29:65` again): 6 of 6 `cmp` 0 | **HOLDS** |

The counts are re-derivable from the logs: `grep -cE ':[0-9]+:[0-9]+: error'`, `grep -cE '^error: .*:[0-9]+:[0-9]+:'` and
`grep -c sorry` on each, beside its `saltbuild EXIT=` line. None of the five logs carries a home-directory path.

## What this used, and what was new
- **One new lemma, `dn_ranges`** (three `inRange`s from DnClaim's premises, by `SR.inRange_of` and `omega`). Otherwise the
  proofs are X86Uw's and X86OutUw's text with musl's names.
- **One new composition:** position 1 of a TWO-region post is `hQ` itself (already rightmost). Position 0 is W's `sep_comm hQ`.
- **A name collision, found before any build:** W's and the c-ares whole's template name the x86 code base `{base : W}`; musl's
  parameter is `base : Int`, so every binder after it would have read the W. The template's binder is `xbase`, and
  `tools/mk_dn_x86.py` now refuses any captured binder named like one of the x86 statement's own (mutant M1, the old name,
  refused rc 2 with nothing written: `logs/mk-dn-x86-mutants.out`). `#stmt_id` compares terms, not binder names, so G1's
  IDENTICAL is unaffected.
- **The generator:** `tools/mk_dn_x86.py` captures everything from musl's own files (TransferDn, EnvDn, StaticsDn, TypedDn,
  SrcDnT, EnvCv, GreenDnJ) and refuses on any mismatch; it checks that the post changes `dest` only.

## Limits (they ride with every use of these statements)
- **The code-size facts `hbytes`, `hNm` and `hNt` stay hypotheses.** **No closed witness exists yet**, so both statements are
  OPEN in the harness's sense (a seat card). The next step is PRICE §3's M C B R G at D4 (the store that
  writes dest; 7–14 logs).
- Row 846's limits: `Triple` is fault freedom plus partial correctness; B1 is ASSUMED; MsgLen is a hypothesis.
- Partial correctness only: a source run that does not terminate is not covered. The x86 side may end in the resource exit,
  which the statement permits.
- `dn_compile`'s three `inRange` premises are still `dn_compile_noovf`'s (the splice keeps them); B1 and MsgLen imply en's and
  src's. The x86 statements take none.
- `attempts/SrcDnTRed.lean` was regenerated (header lines 6–7 only) and NOT rebuilt; its theorem is byte-identical to the one
  bf-972 built red.
