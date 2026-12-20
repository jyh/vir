# RESULTS-STEPS-CARES: how soon c-ares 1.11.0's compiled count returns (STATUS-vir row 1020)

Scored 2026-12-20 by the 308th vir head against PREDICTIONS-STEPS-CARES.md, pinned at b8683820 (06:27:10 -0800) before any line of
the generator or the instance. The order: the pin commit holds the claims model (probes/steps2/cares_claims.py, written by an
executor from the row's brief as a copy of unesc_claims.py with 13 listed changes) and its output, and no generator, instance or
controls file; mk_kj_steps.py was created after it (06:28:56, by the file's birth time). Every build below is judged by its
`saltbuild EXIT` line.

**In one line.** On exactly the premises of `cares_count_x86j_value_reaches` (TotalKj.lean; compared as text by mk_kj_steps.py,
with `unesc_x86j_reaches` as the control that must differ), c-ares 1.11.0's count function (the vulnerable count of
CVE-2016-5180), compiled, reaches within **2,286 + 2,011 · Ln** steps of the x86 model a state that holds the value it returns, Ln
name's capability length (`cares_count_x86j_steps`, Brownfield/S2B/X86KjSteps.lean:69, bf-1281). The function writes no memory, so
the value is its whole answer; the theorem says nothing of the machine's memory besides. Its axioms: propext, Classical.choice,
Quot.sound. As for every result of this layer, the code is T's reading (tools/llvm2s1.py) of clang -O0's output, and T and clang
are trusted.

## What is proved
| theorem | what it says | build |
|---|---|---|
| `kj_labels` | StepsCheckK's `labelsK` accepts the 11 claims (by the kernel; the term has no parameters) | bf-1281, [propext] |
| `kj_start` | the main code reaches label 0 at a price of 38, the constant 0 as x, its word 1 (Ln) the length | bf-1281, [propext] |
| `kj_cheap` | every run of the word program costs at most 38 + 2,245 + 2,011 · d, d from the length word | bf-1281, three axioms |
| `cares_count_x86j_steps` | the line above | bf-1281, three axioms |
| `kj_kx1`, `kj_kx2`, `kj_kx3` | the three controls, each `refusedK … =` the model's list | bf-1282, [propext] |
| `cares_count_x86j_steps_at` | the theorem applied to closed arguments (ClosedKjSteps.lean, by mk_closed_steps.py's new `cares` mode from ClosedKj.lean's `cares_count_x86j_value_reaches_at`) | bf-1283, three axioms |

## The predictions, scored
| | prediction | verdict | evidence |
|---|---|---|---|
| KS1 | StepsCheckK accepts the 11 claims as they stand, at the first build that checks them; no checker line edited, no rule added | **HOLDS** | bf-1281 EXIT=0, err 0; `git diff b8683820` of StepsCheck.lean, StepsCheck2.lean, StepsCheckL.lean, StepsCheckK.lean: empty |
| KS2 | `startL` = `some (38, 0, w)`, the length word at position 1 | **HOLDS** | `kj_start`, bf-1281 (w = 0) |
| KS3 | within 2,286 + 2,011 · Ln, on exactly cares_count_x86j_value_reaches's premises, none added | **HOLDS** | `cares_count_x86j_steps`, bf-1281; mk_kj_steps.py printed: premises EQUAL (1,406 characters), the control DIFFERS (1,639) |
| KS4 | the three standard axioms, nothing else, for the top theorem and the closed call | **HOLDS** | bf-1281, bf-1283 |
| KS5 | the closed call green | **HOLDS** | bf-1283 EXIT=0 |
| KS6 | at most 6 builds from the pin to the closed call, controls included | **HOLDS** | 3: bf-1281, bf-1282, bf-1283 |
| KS7 | KX1 refuses [6]; KX2 [0]; KX3 [2, 3] (the model's lists) | **HOLDS** | bf-1282 EXIT=0: each list proved equal to `refusedK`'s by the kernel |

7 of 7 hold. StepsCheckK's second instance needed no change to the checker, as the price said.

## The route, in builds
Before the pin: the printer (bf-1280; its first try, bf-1276, never started: EXIT=75, the lock wait's 90 minutes, row 1018).
After it: the instance green at its first build (bf-1281, peak footprint 0.38 GB by footprint_guard_all), the controls (bf-1282,
0.43 GB), the closed call (bf-1283, 0.22 GB). The price said 3 to 6 builds; 3 were used.

## Limits
- The bound is in Ln, name's capability length, not in z, the index of name's first zero (z < Ln, a premise). A bound in z needs
  a memory measure (StepsCheckZ's, row 1012) merged with K's let-block and FAULT rules: not done here (PRICE-STEPS-CARES).
- 2,011 is the worst price per advance of p's index (a backslash followed by a zero byte: no skip). The model's 88 word-level runs
  used at most 0.764 of the bound, and the least rate they need is 1,524: no input repeats the worst cycle. Nothing is measured on
  the compiled machine code.
- The claims model is a Python model of chkK; the kernel's acceptance of the claims (`kj_labels`) is what is relied on, and the
  model's control lists were checked against the kernel's (KS7).
- The top theorem's proof is new text, not a copy: mk_dn_steps.py's G route with this term's lemmas (EnvKj.lean's
  `kj_compile_noovf`, TransferKj.lean's `kj_value_typed`, X86Kj.lean's `kj_noFaultPV`, TotalKj.lean's `kj_typed_halts` and
  `kj_roomy`), the route `cares_count_x86j_value` itself takes. The kernel checked it; what it states is compared with the reaches
  theorem by the generator, as text.

## The non-author read
Pending (the next act of row 1020).
