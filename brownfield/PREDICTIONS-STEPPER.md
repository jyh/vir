# STATUS-vir row 532: a block stepper for T's dispatcher, sum_copy as its control — predictions, pinned BEFORE any Lean file

Written 2026-12-01 03:3x PST by the 116th vir head on local branch `brownfield-layer`. Row 530 (PRICE-ADLER-TRIPLE and its Add. 1)
found that the hand method re-walks T's tag dispatch chain rule by rule at every block entry. So adler32_z's 31 blocks would cost
about 2,500 lines. This row builds the stepper that note names and checks it on a program already proved by hand. **When this file
is committed, none of the three Lean files below exists.** The writer is also the builder.

## What is read from the source, before any build
- T emits the dispatcher from its block list (tools/llvm2s1.py:746-749): `ite (eq (fst x) tag_j) body_j REST`, in program
  order with tags 0, 1, 2, …. REST ends in T's FAULT `app (int 0) (int 0)`, or under `--no-default` in the last block's body.
  So one recursive function reads every T dispatcher: `chain k bs d`.
- In Green.lean (269 lines), 10 lines are `app_fix_rule` block entries. Each is followed by a `simp only [Dl, t_sumcopy_body, …]`
  that unfolds the WHOLE dispatcher. After that come up to 7 `ite_false_rule`/`ite_true_rule` lines that walk the tag tests, 35
  such lines in all. `loop` and `green` carry `maxHeartbeats 4000000` and `maxRecDepth 20000`.
- Green.lean's proof proper (`loop` and `green`, lines 123-249) is 127 lines. Its region rules (`ldL`, `ldR`, `stR`, `freeR`,
  `allocL`), its ite and letRet rules and `sumTo`/`Post` are generic or shared, and the new files IMPORT them; they never copy them.
- GreenP.lean already met the one Lean trap here: `Atom.subst` stacked on the folded fix atom blows up whnf. Its fix is a closedness
  lemma (`FatP_subst`, by `Atom.subst_wfB`), which is reused as is.

## The objects
- `Brownfield/Stepper.lean` (library, GENERIC, names no program):
  - `chain k bs d` (T's shape) and `splitN` (reads a chain back, by fuel);
  - `dispatch`: from a value whose tag is k + j, the chain runs block j. It is proved ONCE, by induction on the block list.
  - `dispatch_default`: the same for tag k + length, which runs d (the `--no-default` shape adler32_z uses);
  - `enter` / `enter_default`: one application of a dispatcher's fix atom, then dispatch. One line per block entry.
  - `step_back` and `jump_congr`: two arguments with the same value make the same jump. So a loop invariant is stated AT a jump.
  - three tactics. `vnorm h` is one normalising `simp only` for a block, with the program's closedness lemma h. `vstep` takes one
    in-block step: a let of a value, a branch decided by `omega` over the context, or a load, store or free by Green.lean's region
    rules with bounds by `omega`. `vrun h` repeats `vstep`, normalising after each. vstep FAILS at a jump, an alloc, a ret, a
    branch omega cannot decide, and an access whose bound omega cannot prove, so vrun STOPS there.
- `attempts/GreenStepMut.lean` (the RED, built before the green file): `loop` by the stepper with `hmL : m ≤ L + 1`, one cell short.
- `Brownfield/GreenStep.lean`: `green_st`, sum_copy's green triple with Green.lean's `green` statement, re-proved by the stepper
  as a second proof BESIDE Green.lean (never replacing it). A statement-identity line: `example : type_of% @green = type_of% @green_st := rfl`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| ST1 | `t_sumcopy_body = chain 0 (splitN 64 t_sumcopy_body).1 (splitN 64 t_sumcopy_body).2` closes by `rfl` at the default limits. The list has 7 blocks and the default is T's FAULT. | the bf log; an `example` that the list's length is 7, by `rfl` | an error, raised limits, or another length | blind |
| ST2 | Stepper.lean closes with no program named: `dispatch`, `dispatch_default`, `enter`, `enter_default`, `step_back` and `jump_congr`. Each one's axioms are at most propext, Classical.choice and Quot.sound. | the bf log, `#print axioms` | an error after at most 2 builds of the file, a program-specific premise, or another axiom | blind |
| ST3 | `green_st` closes, and the identity line holds. GreenStep.lean holds NO `ite_true_rule` or `ite_false_rule` (no branch is walked by hand) and no simp set naming `Dl` or `t_sumcopy_body`. `t_sumcopy_body` occurs only in the chain fact and the program's `enter` wrapper. | the bf log; `grep -c` on the file | any of those tokens present, or the proof not closing | blind |
| ST4 | Size. GreenStep.lean is at most 110 lines whole (Green.lean: 269). Its `loop` plus `green_st` is at most 60 lines (Green.lean's `loop` plus `green`: 127). Stepper.lean is at most 220 lines. Every block entry is exactly one `enter` line, which names its tag. | `wc -l`; line spans read from the files | GreenStep > 110, or loop+green_st > 60, or Stepper > 220 | blind |
| ST5 | GreenStep.lean needs NO `set_option` (no raised maxHeartbeats or maxRecDepth). This is the claim that Green.lean's raised limits paid for walking the whole dispatcher, which the stepper never unfolds. | the file; the bf log | any set_option needed for a green build | blind |
| ST6 | The red comes first. GreenStepMut.lean has exactly 1 error, at the `enter` line for tag 5 in `loop`'s `succ` case. vrun stops at block 4's first load, src[0+i], whose bound 0 + i < L omega cannot prove when m ≤ L + 1, so the next line meets a load, not a jump. The `zero` case is green. | the mutant's bf log, the error's line | 0 errors, more than 1, or the error at another line | blind |
| ST7 | At most 6 builds for the row: Stepper at most 2, the red 1, GreenStep at most 2, and one spare. Each build's Data movement is under 30 MB (df before and after). | `saltbuild EXIT=` lines; df | more than 6 builds, or a build over 30 MB | blind |

**What it tests:** whether the cost of a T program's L2 triple is its blocks' OWN lengths plus one line per jump, rather than a re-walk
of the dispatcher at every entry. If ST3-ST5 hold, row 530 (adler32_z) is re-priced from the measured per-block cost before any of
its proof. If they fail, row 530 is re-priced from the failure, as row 532's text says.

**What would show this file wrong:** a row edited after the first build is started.
