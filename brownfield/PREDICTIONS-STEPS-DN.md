# PREDICTIONS-STEPS-DN: how soon the compiled __dn_expand returns (STATUS-vir row 1010)

**PINNED** by the vir seat (305th head), 2026-12-19, before any build of `Brownfield/S2B/X86DnSteps.lean`. Drafted by an executor of
the seat and read whole by the seat, which re-ran dn_claims.py (rc 0; its .out reproduced byte for byte) and regenerated both Lean files
from the .out (only their header line changed, the word DRAFT taken out at the generator). Every number below comes from
`probes/steps2/dn_claims.py` run on `logs/bf-1238.log`, the log of `probes/steps2/DnPaths.lean` (its output is
`probes/steps2/dn_claims.out`); none was worked out by hand. The checker is `Brownfield/StepsCheckG.lean` at c88cec73 (PRICE-STEPS-DN
ADDENDUM 3's fix, green at bf-1252). The instance and its controls are written by `probes/steps2/mk_dn_steps.py` from dn_claims.out;
neither has been built. The table of claims (which words, which rates, which intervals) is a choice made by the script's design; the
least `a` of each claim, the bound and the controls are derived from the prices the printer printed.

## The gap
`dn_x86j_value_reaches` (Brownfield/S2B/TotalDn.lean:80) says that the compiled __dn_expand reaches the value it returns after some
number of x86 steps, and gives no number. Its outer loop is bounded by a program constant (`end - base`, the parameter `en`) stepped
by 2; its copy loop counts nothing down that any claim of StepsCheckL could read.

## What the printer shows (bf-1238; the compiled dispatcher read with StepsCheck's own `cost`)
- 32 labels reached from label 0 (0 to 31); 76 paths: 65 calls, 1 return (label 31, price 1,776), 10 FAULT leaves, each inside a
  let-block; no non-tail call, no case. The main code calls label 0 at price 106 with 20 words: the dest capability in words 14 and 15
  (the main code's words 0 and 1), base's in 12 and 13, 0 at words 5 and 11, and the constant `en` at word 17 (printed 0: the printer ran
  at en = src = space = 0).
- **The outer loop**, the class {7, 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 29}: label 7 tests
  `sext.p32_64 w5 <s ofInt.w64 (w7 + 0)`; label 29 sets w5 to `chk.addNsw.w32 w5 2`. Three simple cycles through label 7; the worst,
  7 -> 8 -> 16 -> 17 -> 18 -> 20 -> 21 -> 23 -> 27 -> 28 -> 29 -> 7, costs 69,510 and stores one cell.
- **The copy loop** 21 -> 22 -> 21: 5,692 + 9,513 = 15,205 a trip; every store is at index w11 into (w14, w15), and w11 + 1 is passed
  after each (22 -> 21, 23 -> 27).
- Labels 0 to 6 are entered with both indexes 0 (`zi`; derived from the calls).

## The route
1. `StepsCheckG.lean` as it is at c88cec73: h = toNat (cdiv (L.toInt - I32 I) k), cdiv x k = (x + k - 1) / k, k = ParG.k = 2 (the outer
   step, read from label 29's call: its I word is `gi 2`); d = toNat (len.toInt - idx.toInt); G-TEST at label 7 gives h >= 1; G-CALL
   at 29 -> 7 lowers h by 2 / 2 = 1; D-STORE at the stores gives d >= 1, D-CALL lowers d by 1; `startG` reads the constant en (boundG).
2. The instance, `Brownfield/S2B/X86DnSteps.lean` (generated): the 32 claims below; `dn_labels` (the kernel, en src space variables);
   `dn_start`; `dn_cheap` by `cheap_mainG`; `dn_x86j_steps` by the argument of `strlcpy_x86_steps` on dn's own lemmas
   (`dn_typed_halts`, `dn_compile_noovf` with `dn_srcInRange_typed`, `dn_value_typed`, `dn_noFaultPV`, `s3_refines_n`, `dn_roomy`).
   The controls, `Brownfield/S2B/X86DnStepsCtl.lean` (generated).

## The claims (from dn_claims.out; h's box "all" is [0, 2^64]; every d box is [0, 2^64]; I = w5, idx = w11, len = w15)
| labels | zi | h: I, L | rx | h in | d = len - idx | rd | a |
|---|---|---|---|---|---|---|---|
| 0 | true | w5, w17 | 54,305 | all | w15 - w11 | 15,205 | 72,951 |
| 1, 2, 3, 4, 6 | true | w5, w7 | 54,305 | all | w15 - w11 | 15,205 | 69,284 · 69,483 · 65,086 · 58,410 · 52,853 |
| 5 | true | w5, w7 | 0 | all | w15 - w11 | 0 | 6,456 |
| 7 | false | w5, w7 | 54,305 | all | w15 - w11 | 15,205 | 48,216 |
| 8, 9, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23, 27, 28, 29 | false | w5, w7 | 54,305 | [1, 2^64] | w15 - w11 | 15,205 | 42,796 · 35,462 · 29,866 · 23,121 · 17,506 · 11,740 · 37,001 · 30,808 · 24,168 · 17,725 · 12,138 · 6,446 · 6,446 · 11,969 · 6,011 · 0 |
| 10, 14, 19, 24, 25, 26, 30, 31 | false | w5, w7 | 0 | all | w15 - w11 | 0 | 6,721 · 6,933 · 7,198 · 20,055 · 14,051 · 7,747 · 7,781 · 1,776 |

The rates are the loops' trips read off the log: rd = one copy-loop trip, 15,205 per unit of d; rx = the worst outer trip net of rd
for the cell it stores, 69,510 - 15,205 = 54,305 per unit of h. h drops by 1 per outer trip (the step 2 over k = 2), so this is half
of 54,305 per unit of en (h = ⌈en / 2⌉). Label 29's a is 0: the outer cycle is exactly paid (6,089 at 29 plus label 7's 48,216 is 54,305 = rx). No label's
a is set by a price check at a test, load or store (dn_claims.out): every a is set by a call's fit or a path's end.

## Predictions
| id | prediction |
|---|---|
| ND1 | No existing file is edited: StepsCheckG.lean is used as it is at c88cec73; the instance and the controls are the two files `mk_dn_steps.py` writes from dn_claims.out (it refuses to overwrite them, and regenerates them byte-identical from the same .out). |
| ND2 | The kernel accepts the 32 claims of the table exactly as written (`dn_labels`, no `a` raised), with en, src and space left variables; `dn_lenG` and `dn_bodyG` (the dispatcher's flag `true`) are green. The module X86DnSteps builds in less than 60 seconds; its footprint (footprint_guard, not a resident set) less than 8 GB, or scored UNMEASURED if the guard sees no process. |
| ND3 | `dn_start`: `startG dnPG main 4 1 4 = some (106, 0, some (BitVec.ofInt 64 en))`: the main code's price 106, label 0, and the bound read as the constant en (lL = 4: no main word is the bound). |
| ND4 | `dn_cheap`: every run of the word program costs at most **73,057 + 54,305 · h + 15,205 · d**, h = ⌈en / 2⌉ (as `(cdiv (BitVec.ofInt 64 en).toInt 2).toNat`), d the length word's toInt. |
| ND5 | `dn_x86j_steps`: on exactly the premises of `dn_x86j_value_reaches`, the compiled __dn_expand reaches the value it returns within **73,060 + 54,305 · ⌈en / 2⌉ + 15,205 · Ld** steps of the x86 model (106 for the main code, 72,951 from label 0, 3 more by `s3_refines_n`'s t + 3), stated as `73060 + 54305 * (NSG.cdiv en 2).toNat + 15205 * Ld`. Premises: mk_dn_steps.py's check reads EQUAL (1,540 characters each; its control, strlcpy_x86_reaches, DIFFERS). Axioms: propext, Classical.choice, Quot.sound at most. |
| ND6 | At most 6 runs of Lean from the first build of X86DnSteps to the first green of `dn_x86j_steps` (PRICE-STEPS-DN: 3 to 5 for the instance; the x86 proof is shaped on strlcpy_x86_steps and was never built). |

## The controls, named before they are run (the a of the table kept; derived by dn_claims.py)
| id | the change | must refuse exactly |
|---|---|---|
| M1 | the checker without D-LOAD and D-STORE (ParG.dload false) | labels 22 and 23 (their calls pass w11 + 1 on a d box whose low end stays 0) |
| M2 | rd 15,205 is 15,204 at the 23 labels with rd > 0 | labels 22 and 23 |
| M4 | k = 1 (ParG.k): h is ADDENDUM 2's g | label 29 alone (gOk: c / k = 2 against the low end 1: the step overshoots the test) |
| M5 | rx 54,305 is 54,304 at the 23 labels with rx > 0 | label 29 alone (its call to 7 asks 6,089 + 48,216 = 54,305 of a + rx · 1 = 54,304) |
| M3 (model only) | arithG without its gl arms (StepsCheckG 136-137) | label 7 (it reads `w7 + 0` as unknown; its G-TEST gives nothing). A rule, not a field: no Lean control without a checker edit. |

In Lean each control is a label-by-label evaluation of the checker (`refusedG`, by `by_kernel`), so a different list is a red. There is
no control for the price check at tests and loads alone: no label's a is set by one (the check is exercised, never binding).

## What would show it wrong
- The script's rules and the checker's arms disagree: then ND2 fails with the table as written, or a control refuses other labels.
- The script's reading of the printer is wrong where it assumes: `wI+c*` is one checked AOp add or subtraction of c; `wI` is the word
  unchanged; `w7*` at label 7 is `w7 + 0` with the word on the left; the main code's word 17 is `BitVec.ofInt 64 en` (ND3; the encoding
  strlcpy's dsize had in `sv_start`); the dispatcher's table entry carries `true` (ND2, as adler's, crc32's and strlcpy's do).
- A premise has to be added to `dn_x86j_steps`, or `s3_refines_n`'s 3 does not carry over (ND5).

## Not claimed
- **A bound in the name's length.** The bound is in en (the outer loop runs at most ⌈en / 2⌉ trips: `i < end - base`, `i += 2`, ADDENDUM
  3's h) and in Ld (each store spends a cell of dest's capability). A name of a few labels in a long message is charged for en; the bound
  is loose there. A bound in the bytes read would need an arm that reads memory.
- **A comparison with runs at concrete inputs.** Unlike strlcpy's NL4, no path interpreter ran the printed paths: dn's tests read loaded
  bytes through 8- and 32-bit ops (`zext`, `and`, `shl`, `or`) the script does not evaluate. The bound is checked only by the model of
  the checker, and then by the kernel.
- Memory: like `dn_x86j_value_reaches`, `dn_x86j_steps` says nothing of the machine's memory besides the answer (`dn_x86j_out_reaches`
  has a memory clause; no steps twin of it is written).
- `ClosedDnSteps` (that the premises can be met, as ClosedSvSteps for strlcpy): not written; `mk_closed_steps.py` has no dn mode (the
  block to copy is ClosedDn.lean's `dn_x86j_value_reaches_at`, line 17).
- A step is one instruction of the Lean x86 model, not a time; en, src and space are constants of the compiled program (one program per
  triple); clang -O0 and T are trusted; nothing is measured on dn_expand's machine code.
