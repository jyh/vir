# PREDICTIONS-UNESC-W-S1 — STATUS-vir row 823 S1: the VALUE skeleton of sudo 1.9.5p2's set_cmnd W twin over its hardened term, and the stepper rules for T's tag dispatch (pinned before its build)

Written 2026-12-06 by the 196th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.** The
objects are committed with this file. PRICE-UNESC-W-0B §2 priced S1 at 2–4 logs; **this pin is S1's SKELETON half** (the form of
the c-ares whole's S1, PREDICTIONS-CARES-WHOLE-S1); the spec (`spec_W(args) = spec_D6(pack(args))`), the precondition on the
tags and the post are S1b, pinned separately. **Every result names the helm's condition (@130,049,419): under `--in-tag` the
caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not
byte-for-byte sudo's caller.** The heap region `call` rests on heapcap's TRUSTED allocator contract.

## Three design facts measured before the pin
1. **The region order is `NewArgv ∗ (call ∗ (s1 ∗ s2))`.** T's per-block memory ops (read from T's AST by the generator's own
   `memops`, a scratch probe first): NewArgv is LOADED only (av's probe, `*av`); call is STORED and loaded (movechk's probe);
   s1 and s2 are loaded ONLY through the tag dispatch. The rules existing before this pin load regions 1–2 (`ldL`, StepW's
   `ldM`) and store regions 2–4 (`stR`/`stM`, `st3`, `st4`); none stores region 1. This order puts the one stored region second
   and needs loads on regions 3 and 4 only, the c-ares whole's order (inputs first, the heap second).
2. **No existing rule steps T's `--in-tag` dispatch.** A read through `from` is
   `let y = (if t = 1 then (let q = ret cap_s1 in let z ← load [q, o] in ret z) else (if t = 2 then … else …)) in rest`.
   `ite_true_rule` is for a TOP-LEVEL `ite`; StepJ's `letIteT_rule` for the poison join's `let y = (if a then ret 0 else e) in rest`
   only; `letRet_rule` for a `let` of a `ret`. **`Brownfield/S2B/StepW4.lean`** (hand-written, generic, names no program) adds:
   `letIte_true_rule`/`letIte_false_rule` and `letLetRet_rule` (each a PURE step through L1's `letStep` congruence, by
   `pure_step_rule`, with its determinism lemma); `ld3`/`ld4` (loads on regions 3 and 4, StepW's `st3`/`st4` for loads);
   `letE_val` (a `let` whose computation returns a known value and keeps the precondition, by `letE_rule`); and `dispLd3`/`dispLd4`
   (the read on region 3 or 4 is `rest` at `f (p + j)`: the value is the region's cell, so `refine` has nothing to guess, a seat
   card). `vstepVW4`/`vrunVW4` = StepW's `vstepVW`, then the five stepping rules. This is PRICE-UNESC-W-0B's
   "ONE generic lemma, the dispatch under tag = j reads s_j", as five small rules.
3. **The W state has 12 slots after the tag** (T's layout): size, d7 (BitVec 64); av, to, from, retval (offsets); NewArgv, call,
   s1, s2 (caps); retval's NULL flag (Bool); from's TAG (Int). `retval` and `from` each appear twice in the layout; the generator
   names the second by its class (`s_retval_nul`, `s_from_tag`) and keys every slot by (class, name).

## The objects
- `Brownfield/S2B/StepW4.lean` (6,772 B), above. Its 10 declarations: `open_census.py` 0 findings.
- `tools/mk_unesc_w_s1.py` (new): refuses unless T regenerates `TL_unesc_w_fixed_mcvj.lean` byte for byte at
  mk_unesc_w_0a.py's FLAGS; derives the chain (28 tested blocks, `splitN 56`), the default (tools/splice_default.py at tag 27: the
  nullable return), `sWv`'s binders and kinds (refused on a class/kind disagreement or a shared binder), the region order (refused
  unless T's caps, with call the heap cap), and the smoke blocks' shapes (refused on any difference: b26 jumps [11], a NewArgv load;
  b25 jumps [26], store/load/store on call; b19 jumps [20], loads s1 and s2 outside the fault arm); the red file's five mutant
  macros are StepW4.lean's own `vstepVW4` text with one alternative deleted each (refused unless the five cover StepW4's rules).
- `Brownfield/GreenUnescWJ.lean` (generated, 9,187 B): `DlWv`/`FatWv`, `wv_chain` and the length example, `dRetWv`/`wv_default`,
  `FatWv_subst`, `sWv`, `PostWv` (the result is v0; NewArgv, s1, s2 unchanged; call holds hC), `TWv`, `goWv`/`goRWv`/`jWv`; the
  smoke lemmas `v28` (the return, flag false), `v26` (NewArgv, region 1), `v25` (call, region 2), `v19a` (tag 1: s1, region 3)
  and `v19b` (tag 2: s2, region 4), all but v28 in CPS, under `vrunVW4`; 13 `#print axioms` lines.
- `Brownfield/GreenUnescWJRed.lean` (generated, 10,392 B): v19a/v19b as `_J` under `vrunVW`; `v19a_noLetIteT`,
  `v19b_noLetIteF`, `v19a_noLetLet`, `v19a_noDisp3`, `v19b_noDisp4`, each under `vrunVW4` less that one rule; `v19a_green`,
  `v19b_green` under `vrunVW4`.
- `open_census.py` over the three Lean files: 0 findings.

## Predictions
| id | prediction |
|---|---|
| US1-1 | The two generated files equal a fresh regeneration by the committed generator into an empty directory (`cmp` 0 each), at the pin and at scoring. |
| US1-2 | bf-887, `PRIO=P1 ./logged-build.sh bf-887 Brownfield.GreenUnescWJ`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. Each of the 13 `#print axioms` lines names only axioms from {propext, Classical.choice, Quot.sound}, never `sorryAx`. |
| US1-3 | `wv_chain`, the length example, `wv_default` and `FatWv_subst` elaborate by `rfl` with no `set_option`, as in the c-ares whole (a term of 68,757 B, a fifth of its 323,692). If not, the failure is a RESOURCE limit at those declarations, fixed by an option at the declaration, never by a changed statement. |
| US1-4 | **The control.** bf-888, `PRIO=P1 ./logged-build.sh bf-888 Brownfield.GreenUnescWJRed`: `saltbuild EXIT≠0`. `v19a_J` and `v19b_J` are red (the stepper before StepW4 stops at the dispatch): exactly one error each, at its `exact jWv` line, 79 and 88. |
| US1-5 | **The rules, one mutant each, in the same build.** `v19a_noLetIteT` (line 97), `v19b_noLetIteF` (106), `v19a_noLetLet` (115), `v19a_noDisp3` (124) and `v19b_noDisp4` (133) are each red with exactly one error at its `exact jWv` line; `v19a_green` and `v19b_green` have 0 errors. bf-888 has exactly 7 errors, in exactly those 7 declarations. |
| US1-6 | 2 logs (bf-887, bf-888), inside S1's priced 2–4 for the skeleton half. |
| US1-7 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files: the pin adds files and modifies none. |

## What would show the design wrong
- v19a or v19b green under `vrunVW` (`_J`): the dispatch needed no new rule after all.
- A mutant GREEN: that rule is not on the path the smoke lemma exercises (then it is dead in the macro, and removed).
- The dispatch's `if t = 1` NOT decided by the macro's `simp … <;> vomega` with a literal tag (the condition is `eq` on Ints; the
  same simp set decides `vstepV`'s top-level `ite`s): a finding for S2, whose tags are variables with a hypothesis `t = 1`.
- A green build that needed a changed statement.
