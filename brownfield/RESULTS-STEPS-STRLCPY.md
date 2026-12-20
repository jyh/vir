# RESULTS-STEPS-STRLCPY: how soon the compiled strlcpy returns (STATUS-vir row 1009)

Scored 2026-12-19 against PREDICTIONS-STEPS-STRLCPY.md, pinned at 9c58e97a (its ADDENDUM 1, LX6, at b8f56c81 before LX6 ran). The
order as the record shows it (the read's F7): no checker or instance file existed in the library at bf-1229 (its source hash,
26d2871592c6919a over 1,124 files, equals the pin's tree), and none was built before the pin; bf-1230, ten minutes after the pin
commit, is the first build with the checker. Builds bf-1230 to bf-1236, each judged by its `saltbuild EXIT` line.

## The result
`strlcpy_x86_steps` (Brownfield/S2B/X86SvSteps.lean): on exactly the premises of `strlcpy_x86_reaches`, strlcpy, compiled with
dsize as a constant, reaches within **10,083 + 1,192 · dsize.toNat + 3,513 · Ls** steps of the x86 model, a state that holds the value it returns
(`BitVec.ofInt 64 L`, L the index of src's first zero). Ls is the src capability's length; dsize is an Int with 0 ≤ dsize among the
premises, so dsize.toNat is dsize. Its axioms: propext, Classical.choice, Quot.sound (bf-1232). `strlcpy_x86_steps_at`
(ClosedSvSteps.lean, bf-1233) applies it to closed arguments: its premises can be met.

Limits, as the theorem states them (the read's F1 restored the standing ones that RESULTS-STEPS-ADLER carries): dsize is a constant
of the compiled program, one program per dsize (the run-time words are the two capabilities only); the steps counted are those of
T's output, MOVECHK's probe loads included; clang -O0 and T are trusted; one byte takes one 8-byte cell. The bound is in the
capability's length, not in L; it says nothing of the machine's memory besides the answer; a step is one instruction of the Lean x86
model, not a time.

## Scores
| id | prediction | score | evidence |
|---|---|---|---|
| NL1 | the checker names no program, at most 1,400 lines, edits no existing file; StepsCheck, StepsRun, StepsMop imported as they are | HOLDS IN PART (the read's F6). For the checker: 1,077 lines, no definition names a program (its header cites strlcpy's loop as the example), it imports StepsCheck2 only. NOT for the row's scripts: two existing scripts were generalised (premises_same.py and mk_closed_steps.py take `strlcpy` as an argument; with none, adler's runs as before, mk_closed_steps's output byte-identical to the committed ClosedAvSteps.lean). No existing Lean file is changed. | `git diff --diff-filter=MDR 9c58e97a` |
| NL2 | the kernel accepts the 16 claims as written, dsize a variable, < 60 s; footprint < 8 GB | HOLDS for the claims and the time: `sv_labels` is green on the generated table (mk_sv_steps.py writes it from strlcpy_claims.out; no `a` raised); the whole module X86SvSteps, sv_labels included, built in 2.5 s. The footprint is UNMEASURED: footprint_guard_all.py watched 0 processes in bf-1231 to bf-1233. Its 3 s poll does not explain it (the read's F2): bf-1231's two lean runs took 5.4 s and 4.1 s and were missed too, and the read found `footprint -p` not returning within 55 s on a plain `sleep`, and a guard of row 996 hung in `footprint -p` since 19:31 (killed by pid by this head). The guard was probably blind for every build of this row; row 1011 holds the fix. No resident set is offered in its place. | bf-1232: `Built Brownfield.S2B.X86SvSteps (2.5s)`; probes/steps2/bf-1232.fg.txt: `watched 0 processes` (and bf-1231, bf-1233) |
| NL3 | strlcpy_x86_steps within 10,083 + 1,192 · dsize + 3,513 · Ls; premises exactly strlcpy_x86_reaches's; three axioms at most | HOLDS. Premises: `premises_same.py strlcpy` reads EQUAL (1,497 characters each), and its control (adler32_x86_steps) DIFFERS. | bf-1232 axioms line; premises_same.py rc 0 |
| NL4 | word level, from the printed prices: no run over the bound in 3,600; 209 meet it | DERIVED AT THE PIN, NOT A TEST (the read's F5): it was the pin's own output and could not fail after it. Its 209 exact hits all have no zero in src and end in a fault, outside the theorem's premises; on the 3,312 runs inside them (a zero in src) every run returns, the least slack is 78 and the largest exact / bound 0.9992. Nothing on machine code. | strlcpy_claims.out; strlcpy_claims_add1.out |
| NL5 | at most 20 runs of Lean from bf-1230 to the first green of strlcpy_x86_steps | HOLDS: 3. bf-1230 red (5 errors, one cause: `obtain rfl` kept `w1'` and the proof named `w1`), bf-1231 red (1 error: a lemma name, `BitVec.toInt_ofNat` for the `ofNat` literal form; `toInt_ofNat'` is the one), bf-1232 green. | logs bf-1230 to bf-1232 |

## The controls (bf-1232; LX6 bf-1236; each a kernel evaluation of `refusedL`, label by label)
| id | the change | predicted | found |
|---|---|---|---|
| LX6 | (ADDENDUM 1) the a of labels 12 and 13 one less each: only the price check at label 12's first load refuses it | [12] | [12] |
| LX0 | rd = 0 at every label | [3, 12] | [3, 12] |
| LX1 | rd 3,512 at labels 0 to 14 | [3, 12] | [3, 12] |
| LX2 | rx 1,191 at labels 0, 1, 2, 3, 5 | [2] | [2] |
| LX3 | without D-LOAD | [3, 12] | [3, 12] |
| LX4 | without the offset in X-TEST | [2] | [2] |
| LX5 | the length word is dst's (word 8) | [3, 12] | [3, 12] |

Each is a theorem `refusedL … = [labels]` by `by_kernel`, so a different list is a red. The script's rule model and the checker's
arms agree on all seven and on the table: the falsifier "the script's rules and the checker's arms disagree" did not fire. Until LX6
(the read's F3) no control reached CHECK, so for that arm the agreement was shown by reading only; a checker without it would have
passed LX0 to LX5. The script's model still differs from the checker where no case here goes (the read's F4): its `*` marks a last
step through a checked AOp, not every step; X-CALL with c > 0 is refused by the script and taken by the checker where it wraps;
constants of 2^63 and over print as negative numbers, which the script skips; the script does not check a call's target, the word
count or that the label exists, and it stops on a refused path rather than refusing the label. And `premises_same.py strlcpy`'s
control is another program's theorem: it shows the comparison is not constant, not that it sees a one-binder change (F9).

## What was built
- `Brownfield/StepsCheckL.lean` (1,077 lines): the checker. A claim `a + rx * x + rd * d` on a box, d = toNat (len.toInt -
  idx.toInt). New against StepsCheck2: the abstract forms `idx c` (an Int offset of the index, through checked AOp adds) and `len`;
  `ldRef` (D-LOAD), `dOk`/`dcut` (D-CALL), `ioff` with `zi` (D-ZERO), the equality of `x + c` (X-TEST), `startL` reading the main
  code's length word. `cheap_labelL`, `cheap_mainL`. From StepsCheck2 it uses Box, low and nbox.
- `Brownfield/S2B/X86SvSteps.lean` and `X86SvStepsCtl.lean`: written by `probes/steps2/mk_sv_steps.py` from strlcpy_claims.out.
- `Brownfield/S2B/ClosedSvSteps.lean`: written by `mk_closed_steps.py strlcpy` from ClosedSv.lean.

## The non-author read (of 788bddf3, by a fresh reader that did not build it): HOLDS WITH CORRECTIONS, F1 to F9
None is about what the theorem states: its premises are the reaches theorem's text, its conclusion is the reaches theorem's plus
`mm ≤ …`, every generated file regenerates byte-identical, and every EXIT, error and axiom figure matches the logs. Taken: F1 the
limits above; F2 NL2's footprint reason; F3 LX6; F4 the script's gaps, stated above; F5 NL4 rescored; F6 NL1 rescored; F7 the order's
evidence (top of this page); F8 a bound in L is argued, not proved (ADDENDUM 1); F9 mk_sv_steps.py reads LX5's length word and the
header's word numbers from the .out (X86SvSteps.lean regenerates byte-identical), and premises_same's control is described above.

## Slips
- bf-1230: five errors at one place, a renamed variable (`w1` after `obtain ⟨rfl, rfl, rfl⟩` is gone; the twin's proof names `w1'`).
- bf-1231: one wrong lemma name.

## Erratum (2026-12-20, STATUS-vir row 1019; the pinned text is not edited)
- "Reaches its answer" (PREDICTIONS-STEPS-STRLCPY.md lines 9 and 71, and X86SvSteps.lean's generated header until this row) said
  more than the theorem. `strlcpy_x86_steps` bounds the steps until the machine holds the value strlcpy returns; it says nothing of
  the bytes strlcpy writes into dst (its docstring: "a state that holds the value it returns. It says nothing of the machine's memory
  besides"), and `strlcpy_x86_reaches`, whose premises it takes, gives the value alone. mk_sv_steps.py's header now says "returns
  its value … says nothing of the bytes strlcpy writes into dst"; X86SvSteps.lean regenerated from it (with strlcpy_claims_add1.out,
  as built; X86SvStepsCtl.lean byte-identical) and rebuilt (bf-1277). Row 1017's non-author read found the phrase (its F1, in sudo's
  step file).
