# RESULTS-DN-X86-CODE — STATUS-vir row 854, step C: musl's x86 code facts at the witness's instance

Scored 2026-12-07 by the 218th vir head against PREDICTIONS-DN-X86-CODE as pinned (5229790b). Two logs of record, bf-981 (green)
and bf-982 (red), after one declared probe (bf-980). **Four predictions HOLD; C1 holds on every Lean clause, and its needle
clause is FALSE AS WORDED** (below). **ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into
base's region within its length.

## Verdict
- **musl's compiled code at the witness's instance `eTyDn 11 4 2` (S1b's D4 parameters), ilen15, base0, meets every code premise
  of X1 and X2** (Brownfield/S2B/CodeDn.lean, namespace `Brownfield.BBD`): its bytes are under 2 ^ 40 by BytesBound's structural
  bound (`boundDn_lt`, `bytesDn_lt`), hence under 2 ^ 64 (`hbytesDn`); every code address is canonical (`hcanonDn`); its buffer
  needs are 21 for main and 39 for the table's one body (`needMainDn`, `needTblDn`).
- Instance facts, CodeWj's form: the parameters reach the main code as immediates, so no fact is claimed for another parameter.
- The kernel decides it in seconds with the default heartbeats: CodeDn built in 4.7 s (the c-ares whole's CodeWj carried
  `maxHeartbeats 4000000`; W's CodeUw built in 3.4 s).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| C1 | bf-981 `Brownfield.S2B.CodeDn`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; `Built … CodeDn (4.7s)`. Its 6 own axiom lines, as pinned: `boundDn_lt`, `needMainDn`, `needTblDn` on `[propext]`; `bytesDn_lt`, `hbytesDn` on `[propext, Quot.sound]`; `hcanonDn` on all three. **The clause "no line naming a timeout or heartbeats" reads 1 line**: log line 3, `saltqueue: QUEUED behind 1 ticket(s) — waiting (no timeout, by ruling)`, the build queue's own wait message, not Lean's (W's bf-927 and bf-930 waited on no ticket and read 0). No Lean timeout or heartbeat error | **HOLDS, the needle clause FALSE as worded** |
| C2 | bf-982 `attempts/CodeDnRed.lean`, after bf-981: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **46:85**, "Tactic `decide` proved that the proposition … is false" (needTblDn at 38). No abort | **HOLDS** |
| C3 | `git diff --name-only --diff-filter=MDR 5229790b^..5229790b`: 0 files (control: `--diff-filter=A` lists the pin's 9 added files); nothing committed after the pin before this file | **HOLDS** |
| C4 | 3 logs for step C: bf-980 (the probe), bf-981, bf-982. The price said 2–3 | **HOLDS** |
| C5 | A fresh regeneration into scratch, `--probe` then `--log logs/bf-980.log`: 3 of 3 `cmp` 0 | **HOLDS** |

**The rule C1's clause broke:** a needle for a Lean failure (`timeout|heartbeats`) also matches the queue's text when a build
waits. Read a hit before scoring it; key the needle on Lean's message forms (`deterministic) timeout`, `maxHeartbeats`).

## Disclosed (this head)
- `tools/open_census.py` over the three files read **9 findings, all REDECLARED**: each of CodeDn's nine names is also declared
  by the probe `attempts/CodeDnProbe.lean` in the same namespace. No file imports both (the probe is an audit file; the red
  uses `Brownfield.BBD.R`), and W's CodeUw/CodeUwProbe pair reads the same 9. **The pin was committed in the same command as
  the census, before I read its rc** (a seat card: commit only on a gate's own rc 0). The pin claims nothing about
  the census; its output is committed as `logs/code-dn-open-census.out`.

## Limits
- ilen15 is x86lean's coarse length model: every non-branch instruction counts as 15 bytes, as in every witness here.
- `hstub` is the layout's and is not here; step B decides it at the instance.
- **musl's two x86 statements are still OPEN.** Step B applies them at D4's contents with these facts, R supplies the run (fuel
  about 650, PRICE ADDENDUM 1), and G grounds both.
