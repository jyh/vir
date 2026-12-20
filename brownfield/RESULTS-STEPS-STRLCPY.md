# RESULTS-STEPS-STRLCPY: how soon the compiled strlcpy returns (STATUS-vir row 1009)

Scored 2026-12-19 against PREDICTIONS-STEPS-STRLCPY.md (pinned at 9c58e97a, before any line of the checker). Builds bf-1230 to
bf-1233, each judged by its `saltbuild EXIT` line.

## The result
`strlcpy_x86_steps` (Brownfield/S2B/X86SvSteps.lean): on exactly the premises of `strlcpy_x86_reaches`, the compiled strlcpy
reaches, within **10,083 + 1,192 · dsize.toNat + 3,513 · Ls** steps of the x86 model, a state that holds the value it returns
(`BitVec.ofInt 64 L`, L the index of src's first zero). Ls is the src capability's length; dsize is an Int with 0 ≤ dsize among the
premises, so dsize.toNat is dsize. Its axioms: propext, Classical.choice, Quot.sound (bf-1232). `strlcpy_x86_steps_at`
(ClosedSvSteps.lean, bf-1233) applies it to closed arguments: its premises can be met.

Limits, as the theorem states them: the bound is in the capability's length, not in L; it says nothing of the machine's memory besides
the answer; a step is one instruction of the Lean x86 model, not a time.

## Scores
| id | prediction | score | evidence |
|---|---|---|---|
| NL1 | the checker names no program, at most 1,400 lines, edits no existing file; StepsCheck, StepsRun, StepsMop imported as they are | HOLDS for the checker: 1,077 lines, no definition names a program (its header cites strlcpy's loop as the example), it imports StepsCheck2 only. NOT for the row's scripts: two existing scripts were generalised (premises_same.py and mk_closed_steps.py take `strlcpy` as an argument; with none, adler's runs as before, mk_closed_steps's output byte-identical to the committed ClosedAvSteps.lean). No existing Lean file is changed. | `git diff --diff-filter=MDR 9c58e97a` |
| NL2 | the kernel accepts the 16 claims as written, dsize a variable, < 60 s; footprint < 8 GB | HOLDS for the claims and the time: `sv_labels` is green on the generated table (mk_sv_steps.py writes it from strlcpy_claims.out; no `a` raised); the whole module X86SvSteps, sv_labels included, built in 2.5 s. The footprint is UNMEASURED: footprint_guard_all.py watched 0 processes in bf-1231 to bf-1233 (it polls every 3 s; the module took 2.5 s). No resident set is offered in its place. | bf-1232: `Built Brownfield.S2B.X86SvSteps (2.5s)`; probes/steps2/bf-1232.fg.txt: `watched 0 processes` (and bf-1231, bf-1233) |
| NL3 | strlcpy_x86_steps within 10,083 + 1,192 · dsize + 3,513 · Ls; premises exactly strlcpy_x86_reaches's; three axioms at most | HOLDS. Premises: `premises_same.py strlcpy` reads EQUAL (1,497 characters each), and its control (adler32_x86_steps) DIFFERS. | bf-1232 axioms line; premises_same.py rc 0 |
| NL4 | word level, from the printed prices: no run over the bound in 3,600; 209 meet it | HOLDS as derived at the pin (strlcpy_claims.out); nothing new is measured, and nothing on machine code. | strlcpy_claims.out |
| NL5 | at most 20 runs of Lean from bf-1230 to the first green of strlcpy_x86_steps | HOLDS: 3. bf-1230 red (5 errors, one cause: `obtain rfl` kept `w1'` and the proof named `w1`), bf-1231 red (1 error: a lemma name, `BitVec.toInt_ofNat` for the `ofNat` literal form; `toInt_ofNat'` is the one), bf-1232 green. | logs bf-1230 to bf-1232 |

## The controls (bf-1232, each a kernel evaluation of `refusedL`, label by label)
| id | the change | predicted | found |
|---|---|---|---|
| LX0 | rd = 0 at every label | [3, 12] | [3, 12] |
| LX1 | rd 3,512 at labels 0 to 14 | [3, 12] | [3, 12] |
| LX2 | rx 1,191 at labels 0, 1, 2, 3, 5 | [2] | [2] |
| LX3 | without D-LOAD | [3, 12] | [3, 12] |
| LX4 | without the offset in X-TEST | [2] | [2] |
| LX5 | the length word is dst's (word 8) | [3, 12] | [3, 12] |

Each is a theorem `refusedL … = [labels]` by `by_kernel`, so a different list is a red. The script's rule model and the checker's
arms agree on all six and on the table: the falsifier "the script's rules and the checker's arms disagree" did not fire.

## What was built
- `Brownfield/StepsCheckL.lean` (1,077 lines): the checker. A claim `a + rx * x + rd * d` on a box, d = toNat (len.toInt -
  idx.toInt). New against StepsCheck2: the abstract forms `idx c` (an Int offset of the index, through checked AOp adds) and `len`;
  `ldRef` (D-LOAD), `dOk`/`dcut` (D-CALL), `ioff` with `zi` (D-ZERO), the equality of `x + c` (X-TEST), `startL` reading the main
  code's length word. `cheap_labelL`, `cheap_mainL`. From StepsCheck2 it uses Box, low and nbox.
- `Brownfield/S2B/X86SvSteps.lean` and `X86SvStepsCtl.lean`: written by `probes/steps2/mk_sv_steps.py` from strlcpy_claims.out.
- `Brownfield/S2B/ClosedSvSteps.lean`: written by `mk_closed_steps.py strlcpy` from ClosedSv.lean.

## Slips
- bf-1230: five errors at one place, a renamed variable (`w1` after `obtain ⟨rfl, rfl, rfl⟩` is gone; the twin's proof names `w1'`).
- bf-1231: one wrong lemma name.
