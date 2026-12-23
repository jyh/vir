# RESULTS-MUSL-M2-VERSIONS-V112 — M2 against upstream's v1.1.2, one post (STATUS-vir row 880, step L of PRICE-MUSL-M2-VERSIONS-V112), scored against PREDICTIONS-MUSL-M2-VERSIONS-V112 (10f76d9d)

Scored 2026-12-07 by the 237th vir head on local branch `brownfield-layer`. **5 of 5 HOLD. `Brownfield.DNV.M2V.dn_versions_m2_v112`
is proved** (bf-1056, `saltbuild EXIT=0` at the first build, 0 errors in both orders, no `sorry`). For every input meeting the
caller's contract at which v1.1.2's walk stays inside BACK2 (every pointer it follows points back; it ends before its counter;
where it refuses a label at its room of 254, M2 refuses it at 256 too), v1.1.2's closed hardened term and M2's meet the SAME
post: v1.1.2's spec value, with dest holding its cells and base unchanged. Three kernel-decided counterexamples show each
clause is needed *(2026-12-08, O111, a non-author read: the kernel decided that each input is OUTSIDE BACK2 and that the two specs differ there; WHICH clause excludes it is the census's drop-one mutants, tools/dn_m2_v112_census.py, and a reading of back2; written on this line so no line of a chain file moves)*, and the red controls (bf-1057) fail at exactly the three pinned sites. **ASSUMED (B1, T's ONE-REGION rule):**
end and src are offsets into base's region within its length.

| | log | `saltbuild EXIT` | errors (both orders) | what |
|---|---|---|---|---|
| bf-1055 | `logs/bf-1055.log` | 0 | 0 | the declared probe, `attempts/DnBack2Probe.lean`: `(0, 19, 619)` (audit, 3 s) |
| bf-1056 | `logs/bf-1056.log` | 0 | 0 | Brownfield.DnVersionsM2V112 (`Built … (1.5s)`; 08:12:42 to 08:12:45 PST by `date`; footprint 275 MB, one sample) |
| bf-1057 | `logs/bf-1057.log` | 1 | 3 | the controls, `attempts/DnVersionsM2V112Red.lean` (audit, 2 s) |

## Scores
- **VL1 HOLDS.** bf-1056: EXIT=0 at the FIRST build; `:L:C: error` 0, `error: …:L:C:` 0, plain `grep -c error` 0,
  `declaration uses 'sorry'` 0, `(deterministic) timeout`/`maxHeartbeats` 0. The file's name appears on 9 lines of the log,
  all of them its axiom lines: no warning in the file. `walkM2_of_walk` closed with the template's skeleton at the first build.
- **VL2 HOLDS.** The file's own 9 lines (DnVersionsM2V112.lean:188–196): `[propext, Quot.sound]` for `walkM2_of_walk` and
  `dnSpecM2_of_dnSpec`; `[propext]` for `fwd_outside`, `bound_outside`, `clamp_outside`; `[propext, Classical.choice,
  Quot.sound]` for `dn_versions_m2_v112`, `dn_versions_v112_D1`, `_D2`, `_D4`. None names `sorryAx`. (The log also replays
  the imported DnVersionsM2's lines; they are not counted.)
- **VL3 HOLDS.** bf-1057: EXIT=1, exactly 3 errors (3 file-first, 0 error-first, plain 3), each "Tactic `decide` proved that
  the proposition … is false", at **12:69** (VL1: `DNS.dnBack2 mX4 (↑mX4.length) 0 10 = true`), **15:69** (VL2:
  `DNS.dnBack2 mX1 (↑mX1.length) 0 10 = true`) and **18:92** (VL3: `false = true`, after the rewrite by `clamp_outside`).
  Nothing else errs, so each control's other premise (src ≤ end) is true and the domain is the premise that fails.
- **VL4 HOLDS.** 3 logs (bf-1055 to bf-1057), inside the price's 2–4 for step L (the template's 2, plus the probe).
- **VL5 HOLDS.** `git diff --name-only --diff-filter=MDR 10f76d9d^..10f76d9d` printed 0 files at scoring (control:
  `--diff-filter=A` 8, the pin's added files); the working tree modified no tracked file.

## What the proof says, and what it does not
- **M2 and v1.1.2 agree on BACK2 at L2,** with v1.1.2's own spec as the value. v1.1.2 needs no domain for its side
  (`dn_total`). M2's side is `dnM2_claim` at v1.1.2's iteration count, whose spec premise `dnSpecM2_of_dnSpec` gives.
- **Off BACK2 the two differ in both directions** (the census, logs/dn-m2-v112-census.out; each clause here by a closed
  kernel fact *(2026-12-08, O111: the kernel fact is "outside BACK2, and the specs differ"; the clause is the census's)*):
  - **FWD** (`fwd_outside`, census EXTRA X4, space 10): v1.1.2 returns 2 with `[97, 0]` through a pointer forward, and
    M2 returns −1 with nothing written. M2 is the stricter one.
  - **BOUND** (`bound_outside`, census EXTRA X1, space 10): v1.1.2's counter stops a backward loop at −1 after 2 cells,
    and M2 stops at its room, −1 after 10. On 5 of the census's 200,000 random cases, M2 returns a name that v1.1.2's
    counter refuses.
  - **CLAMP** (`clamp_outside`, `mK`, space 300): v1.1.2 refuses the fourth 63-byte label at its room of 254 (−1 after 192
    cells), and M2 returns 257 with 256 cells.
- Witnesses inside: D1 (census T1, where v1.1.1 writes past dest: both return −1 after 4 cells), D2 and D4. D3 (a pointer
  to itself) is outside BACK2 by its pointer clause, though both return −1 with nothing written there (the census's FWD
  class holds 23 such agreeing cases): the domain is sufficient, not necessary.
- So M2's packet part 5 now has both comparisons: against the bug (`dn_versions_m2`, on v1.1.1's backward walks within 256)
  and against upstream's fix (this theorem).
- LIMITS: B1 assumed; posts are about T's terms over VIRC, not x86 code (row 881 prices that); BACK2 is a Bool along
  v1.1.2's walk, decided per input, not a closed-form description of the inputs.

## Receipts
- Pin 10f76d9d: DnVersionsM2V112.lean, attempts/DnVersionsM2V112Red.lean, attempts/DnBack2Probe.lean and its generator
  tools/mk_dn_back2_probe.py, logs bf-1055, mk-dn-back2-probe.out, open-census-dn-versions-m2-v112.out (0 findings). Gates
  over 70bf8d1f..10f76d9d: paths, infra, trailers, prose, the body arm over the message, each rc 0. 0 home paths in the three
  logs.
- ROW 880 DONE in 3 logs. M2's version work at L2, against both releases: 5 logs (row 865 step 4's 2, this row's 3).
