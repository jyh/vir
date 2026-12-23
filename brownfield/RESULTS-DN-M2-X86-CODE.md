# RESULTS-DN-M2-X86-CODE — STATUS-vir row 876, step C: M2's x86 code facts at the witness's instance

Scored 2026-12-07 by the 235th vir head against PREDICTIONS-DN-M2-X86-CODE as pinned (4eddbd83). Two logs of record, bf-1041
(green) and bf-1042 (red), after one declared probe (bf-1040). **All five predictions HOLD.** **ASSUMED (B1, T's ONE-REGION
rule), with every result:** end and src are offsets into base's region within its length.

## Verdict
- **M2's compiled code at the witness's instance `eTyDnM2 11 4 2` (S1b's D4 parameters, in M2's domain), ilen15, base0, meets
  every code premise of X1 and X2** (Brownfield/S2B/CodeDnM2.lean, namespace `Brownfield.BBDM2`):
  - its bytes are under 2 ^ 40 by BytesBound's structural bound (`boundDnM2_lt`, `bytesDnM2_lt`), hence under 2 ^ 64
    (`hbytesDnM2`);
  - every code address is canonical (`hcanonDnM2`);
  - its buffer needs are 18 words for main and 33 for the table's one body (`needMainDnM2`, `needTblDnM2`); v1.1.2's were 21
    and 39.
- These are an instance's facts: the parameters reach the main code as immediates (CodeWj's form).
- The kernel decides them with the default heartbeats: CodeDnM2 built in 3.4 s.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| MC1 | bf-1041 `Brownfield.S2B.CodeDnM2`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; 0 `:L:C: error` lines naming heartbeats or a timeout; `Built … CodeDnM2 (3.4s)`. Its 6 own axiom lines, as pinned: `boundDnM2_lt`, `needMainDnM2`, `needTblDnM2` on `[propext]`; `bytesDnM2_lt`, `hbytesDnM2` on `[propext, Quot.sound]`; `hcanonDnM2` on all three | **HOLDS** |
| MC2 | bf-1042 `attempts/CodeDnM2Red.lean`, after bf-1041: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **46:91**, "Tactic `decide` proved that the proposition … is false" (needTblDnM2 at 32). No abort (no EXIT=134) | **HOLDS** |
| MC3 | `git diff --name-only --diff-filter=MDR 4eddbd83^..HEAD`: 0 files (control: `--diff-filter=A` lists the pin's 6 added files), measured before this file's commit | **HOLDS** |
| MC4 | 3 logs for step C: bf-1040 (the probe), bf-1041, bf-1042 (v1.1.2's: 3) | **HOLDS** |
| MC5 | A fresh regeneration into scratch, `--probe` then `--log logs/bf-1040.log`: 3 of 3 `cmp` 0 | **HOLDS** |

None of the three logs carries a home-directory path.

## Limits
Facts at one instance (D4), not every store's; ilen15 and base0 are the witness's choices, as in v1.1.2's step C.
