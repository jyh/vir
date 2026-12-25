# STATUS-vir row 562: the x86 edge for zlib crc32_z — the PRICE, scored against PREDICTIONS-CRC32-X86 (549c6e4)

> ⚠️ **SUPERSEDED PRICE (row 563, CENSUS-S2B.md, the same day):** the "24–55 builds" below is WITHDRAWN as the edge's price. It
> assumed that S2's compiler accepts T's cap shapes, and it does not: `opCode` takes a cap only as a variable, and `lower2A` lowers a cap
> constant to no words. The restated price is about 32–71 builds (route T-LET) or 39–94 (route COPY). The scores below stand.

Written 2026-12-01 by the 125th vir head on local branch `brownfield-layer`. The order: the predictions (549c6e4); the probe
X86Crc32Probe.lean (05d6547), then bf-198 GREEN (99da691); then the reads below. Nothing on the edge is proved here.

## The price, in one paragraph
Of compile_x86's source-side premises, the crc32 terms meet every one except ⊢₂ (PX1, measured). They carry no alloc, no free and no
store (a census of both terms), so of the brownfield brief's Addendum 7 route only item 1 is needed: **S2-B typing, 10–30 builds plus
5–15 for the lift's annotations**. The target side (a layout, a witness, the run) adds about **9 builds**, which is what the router's
R1–R3 took on the second heavy slot (k7-040 to k7-048, RESULTS-ROUTER-R1..R3; one pin build before them). **Total: about 24–55 builds**, against
Addendum 7's 50–135 for T's terms in general. At Addendum 7's measured 6.8 min a build, that is 2.7–6.2 hours of build time, and it
doubles for the proofs written between builds, as Addendum 7 doubles it. One risk that Addendum 7 named is LIVE here: every load's
cap operand in these terms is a projection, never a variable (below), so an S2 lemma that assumes a cap-typed value is only ever a
variable would break the estimate. That census is the first act (row 563).

## Scores
| id | measured | verdict |
|---|---|---|
| PX1 | bf-198 (`saltbuild EXIT=0`, 0 errors in both orders): `Tm.ok2` and `Fragment2.ok` decide `true` on CRO's `eCrc 0 0 1 1` and CM's `eCrcM 0 0 1 1` (`decide +kernel`, `[propext]`). The control, the same test at crc = 2⁶³, decides `false`. `Fragment.ok` was already `rfl` for every argument. | **HOLDS** (at this tuple) |
| PX2 | ⊢₂ fails, and NOT for row 515's reason (neither term has a constant-headed app). Read from l2/VIRL2/Typing2.lean :32-75 against the terms' text. The wall has **three faces, and PX2 named one**: (i) the entry's argument holds two cap constants (`.const (.cap ARG_buf)`, `.const (.cap ARG_crc_table)`), and `HasTypeA₂` has no rule for a cap constant at all; (ii) every load's cap operand is a projection of the state variable: 18 of 18 in TL_crc32 and 27 of 27 in TL_crc32_mcj (counted by `grep -oF` and by Python, which agree), while ⊢₂'s `load` rule takes only `.var n` with `Γ[n]? = some tcap`; (iii) the dispatcher's `fix` would need a state type holding two caps, and the `fix` rule (and `var`'s) requires `hasCap … = false`. This is a read: no Lean proves untypability for every lift. `inferT` cannot measure it, because at an `app` it reads only the head (`.fix tunit tunit _` infers `tunit`), so it would return `some` here. | **HOLDS, NARROWER THAN MEASURED** |
| PX3 | Items 2 and 3 of Addendum 7 are not needed: both terms have 0 alloc, 0 free and 0 store (`grep -oF` census). For the SOURCE side, item 1 alone holds: 15–45 builds. As a price for the EDGE, PX3 left out the target side, which is about 9 builds by row 528's measured R1–R3. | **HOLDS for the source side; LOW as the edge's price (24–55)** |
| PX4 | x86lean at master 9b5bb4d8bd2b (a shallow clone, read only): no path names CRC (421 tree entries, untruncated; 409 files). That zero was a false zero for the question: CRC appears in the CONTENTS of 20 files. X86/Program.lean :814-945 holds the VOCABULARY that `crc32_x86_correct` is stated over (`Loaded`, `Separated`, `SysVCall`), and says the statement itself is deliberately not in the file. Its spec, `Crc32.Bits.crc32BitSerial`, is pinned outside x86lean, and paris's reference proof R1 is WITHHELD. In SaltBench's public x86 PoC records (saltbench main ae0413ba8176, harness/systems-x86/RESULT-x86-crc32-*.md), salt-diet cells reached a kernel-checked TARGET on the three axioms for MODEL-WRITTEN routines (clbkcs01, clbkcs03), and their proofs live off-tree. So x86lean has no CRC-32 theorem (prediction (a)), and none of that work concerns clang's code for zlib's crc32_z. **But "the first comparison is of VALUES" is FALSE:** a for-every-input x86 statement exists to compare against, so the comparison can be of STATEMENTS. | **PART HOLDS, PART FALSE** |
| PX5 | The probe took one build (bf-198). Nothing in the S2-B typing was started. | **HOLDS** |

## What the comparison would be
VIR's edge for crc32_z, once built, ends in compile_x86's conclusion: the compiled x86-64 refines the L2 program, which computes
`crc32Val` (row 561). paris's `crc32_x86_correct` concludes that the routine's `rax` equals `crc32BitSerial msg`, under
`Loaded`, `Separated` and `SysVCall`. The two meet at the spec (crc32Val against crc32BitSerial, which is a one-lemma question once
both are in one build) and at the calling convention (whether compile_x86's layout and witness can be stated in x86lean's
`SysVCall` and `Separated`). Nothing withheld was opened for this row: not R1, not the card, and not the hidden inputs.

## Limits
- PX1 is decided at one tuple; S2's range test depends on crc's value (the control shows exactly that).
- PX2's three faces are a read of the rules against the term's text, not a theorem.
- The price is built from Addendum 7's estimate and row 528's count. Neither is a measurement on crc32's own S2-B proof.
