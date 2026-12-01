# STATUS-vir row 563: the S2-B census — scored against PREDICTIONS-S2B-CENSUS (a7667a0), at jyh/vir master 0fdf514a4c3f

Written 2026-12-01 by the 125th vir head on local branch `brownfield-layer`. A READ: `git show` and `git grep` at 0fdf514 (the forge's
master; the local checkout is 11 commits behind it and was not used). No Lean, and no file of S2 is changed.

## The finding in one paragraph
Addendum 7 is right that S2's PROOFS never read ⊢₂'s cap rules, but the COMPILER itself takes a capability only as a variable. In
Lower2.lean, `opCode` lowers `load` and `store` only when the cap operand is `.var n` (by the cap's frame offset, :35-36), and any
other operand becomes `placeholder` (:38). `lower2A` lowers a cap CONSTANT to no words at all (`.imm []`, :46). The VIR driver supplies
a cap as a variable in Γ₀ (`[tcap]` with Δ₀ = `[true]`, the value through `EnvRel`; Driver.lean :99-112). T's crc32 terms do the
opposite on both counts: their two caps are constants at the entry, and every load takes a projection (18 of 18, 27 of 27; row 562).
So S2-B is not "a typing alone": either T (or the lift) must put each cap in a variable, or a brownfield copy of the compiler's
memory cases must accept a cap atom. **The price is RAISED.**

## Scores
| id | measured at 0fdf514 | verdict |
|---|---|---|
| SB1 | `hasCap`, `Mask.` and `Split`: 0 hits in Sim2.lean (71,346 B), S2.lean (9,202 B) and NoOvf.lean (24,936 B), and 0 in all 20 compiler/VIRC files. The controls: the same needles hit Typing2.lean 8, 7 and 6 times, and the same `git grep` finds `HasType₂` in 7 compiler files. | **HOLDS** |
| SB2 | `VRel` (Sim2.lean :160) has `cap` (:165, two words `[lay p, n]`) and a compositional `pair` (:170). `VTy` has the same pair (:230-232). | **HOLDS** |
| SB3 | Real, and wider than the simulation. The sites that take a cap only as `.var n`: the compiler's `opCode` load and store cases (Lower2 :35-36, all other operands → `placeholder`); `lower2A`'s cap-constant case (`.imm []`, :46); Sim2's `step_load` and `step_store` (stated over `[.var n, …]`, 9 and 9 mentions); NoOvf's `heads_load` and `heads_store` (6 and 6), reached from the ⊢₂ derivation's `load` case (NoOvf :330). `free` has no such site: Tm.ok2 rejects it before S2. Counted by `grep -cF` per file; NoOvfSrc, Compose and Driver read 0. | **HOLDS, WIDER** |
| SB4 | RAISED, as SB4 allowed: the sites are not only proof cases but the compiler's own lowering of cap atoms. | **HOLDS (RAISED)** |

## The price, restated (estimates, not measurements)
Two routes. Both keep S2 and S3 frozen, as Addendum 7 requires.
- **Route T-LET (recommended).** T emits each cap where ⊢₂-style lowering wants it: a `letE tcap (ret <projection>)` before each load,
  and the entry taking buf's and the table's caps as variables (Γ₀ = `[tcap, tcap]`, the driver's shape) in place of constants. The
  existing `opCode` load case then applies, so the compiler is unchanged. The cost is a T row (rows 557 and 558 each took 1–3 builds
  plus their arms; taken here as 2–5), re-proving crc32's L2 safety and value over the new term (rows 555–561 took 18 builds from scratch, bf-180 to
  bf-197 by the logs' headers, and a re-run on the same stepper is estimated at 6–12), and Addendum 7's item 1 (the typing, 15–45). **About 32–71 builds with the
  target side.** Its risk: the L2 statements change from `.const (.cap b)` to Γ₀ variables, so every crc32 theorem is restated.
- **Route COPY.** Brownfield copies of `opCode`'s memory cases, `lower2A`'s cap case, `step_load`, `step_store`, `heads_load` and
  `heads_store` accept a cap atom. That probably needs a word-level load from a two-word operand, a new WCode form, and then an S3
  case (Addendum 7's item 3 rate, 15–40), with item 1 (15–45). **About 39–94 builds with the target side.**
- Row 562's 24–55 is **withdrawn** as the edge's price: it assumed the compiler accepts T's cap shapes, and it does not.

## Limits
- The counts are per-file text counts of the operand shape, each with a control. The sites were read in context at the lines cited,
  but no proof of S2-B was attempted, so a site that needs more than a case split is not ruled out.
- Both routes' build figures are extrapolated from earlier rows' counts.
