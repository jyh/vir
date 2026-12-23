# RESULTS-STEPS-CARES-PLAIN: how soon the plain translation of c-ares 1.11.0's count returns, and what hardening costs (STATUS-vir row 1021)

Scored 2026-12-20 by the 308th vir head against PREDICTIONS-STEPS-CARES-PLAIN.md, pinned at ceb71718 (06:36:19 -0800) before any
line of the generator or the instance: the pin holds the claims model (cares_plain_claims.py, made by a script from row 1020's with
six named changes) and its output; mk_kv_steps.py came after it: its docstring names the pin's sha (*corrected after the read of rows 1018-1020, F3: this said "by
the file's birth time", which is the last write's*). Every build below is
judged by its `saltbuild EXIT` line.

**In one line.** On exactly the premises of `cares_count_x86_value_reaches` (TotalKv.lean; compared in the two FILES by
premises_same.py's pair (`cares-plain`: EQUAL; its near-miss control, the value theorem, DIFFERS)), c-ares 1.11.0's count, compiled from T's PLAIN `--cap-var` term, reaches within
**2,115 + 1,840 · Ln** steps of the x86 model a state that holds the value it returns (`cares_count_x86_steps`,
Brownfield/S2B/X86KvSteps.lean:70, bf-1285; rebuilt at bf-1296 after the read's F7). With row 1020's `cares_count_x86j_steps` (2,286 + 2,011 · Ln, the `--poison-join` term
of the same function), the two proved bounds differ by exactly **171 + 171 · Ln** steps: 57 per byte the loop tests, three tested
loads per advance on the worst cycle and three on the way out. Axioms: propext, Classical.choice, Quot.sound. The code is T's
reading of clang -O0's output, and T and clang are trusted.

## What is proved
| theorem | what it says | build |
|---|---|---|
| `kv_labels`, `kv_start` | StepsCheckK accepts the 11 claims; the main code reaches label 0 at 38, x the constant 0, word 1 the length | bf-1285, [propext] |
| `kv_cheap` | every run of the word program costs at most 38 + 2,074 + 1,840 · d | bf-1285, three axioms |
| `cares_count_x86_steps` | the line above | bf-1285, three axioms |
| `kv_kx1`, `kv_kx2`, `kv_kx3` | the controls, each `refusedK … =` the model's list | bf-1286, [propext] |
| `cares_count_x86_steps_at` | the theorem at closed arguments (ClosedKvSteps.lean, mk_closed_steps.py's new `cares-plain` mode from ClosedKv.lean) | bf-1287, three axioms |

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| KP1 | the 11 claims accepted at the first build; no checker line edited | **HOLDS** | bf-1285 EXIT=0, err 0; `git diff ceb71718` of the four StepsCheck files: empty |
| KP2 | `startL` = `some (38, 0, 0)` | **HOLDS** | `kv_start`, bf-1285 |
| KP3 | within 2,115 + 1,840 · Ln, on exactly the reaches theorem's premises | **HOLDS** | `cares_count_x86_steps`, bf-1285; premises_same.py `cares-plain` (c459027f): EQUAL (1,310 characters), the near miss DIFFERS (1,198) |
| KP4 | the three axioms for the top theorem and the closed call | **HOLDS** | bf-1285, bf-1287 |
| KP5 | the closed call green | **HOLDS** | bf-1287 EXIT=0 |
| KP6 | at most 4 builds from the pin to the closed call | **HOLDS** | 3: bf-1285, bf-1286, bf-1287 |
| KP7 | KX1 [6], KX2 [0], KX3 [2, 3] | **HOLDS** | bf-1286 EXIT=0, each by the kernel |
| KP8 | the hardened bound exceeds this one by exactly 171 + 171 · Ln | **HOLDS** | 2,286 - 2,115 = 171 and 2,011 - 1,840 = 171, the constants of the two proved statements (X86KjSteps.lean:70, X86KvSteps.lean:70) |

8 of 8 hold.

## The route, in builds
The printer (bf-1284, row 1021's price, 0d43092d), then bf-1285 (0.37 GB), bf-1286 (0.39 GB), bf-1287 (0.63 GB), by
footprint_guard_all. The claims model's first two runs refused (rc 1) with named reasons, each now a named change (Y2: the term's def
names; Y6: C4 has no FAULT leaf to walk on); both runs were before the pin, and no Lean ran in them.

## Limits
- Both bounds are upper bounds, each at its own worst cycle; their difference is a difference of bounds, not of two measured runs.
  The model's runs give the same picture (the least rates they need: 1,524 hardened, 1,413 plain), but nothing is measured on the
  compiled machine code.
- One C function. The cost of `--poison-join` is per tested load here (57 steps); a function that tests fewer bytes per advance pays
  less.
- As row 1020: bounds in Ln, not z.

## The non-author read
The read of rows 1018 to 1020 (the seat's reader brief of row 1020) was briefed before this row; this row is read at its own.

## A note (the follow-up read's F13)
KP8's 171 + 171 · Ln is exact arithmetic on the two statements, but the two theorems are not over the same premises: only the
hardened one takes `hbyte` (every cell of name a byte), and their room differs (the hardened code needs 12 more ENV words and one
more frame, kj_roomy against kv_roomy). And 171 per advance is the worst cycle's (a backslash before the zero), which no run can
repeat; the worst cycle that CAN repeat (1 -> 2 -> 5 -> 6 -> 1) differs by 114 per advance (1,562 against 1,448), 7.9 %, not the
9.3 % that PRICE-STEPS-CARES-PLAIN and commit 0d43092d's subject state.
