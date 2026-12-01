# STATUS-vir row 521, step 4: the calling contract on layU is satisfiable — scored (PREDICTIONS-TARGET-B8 W1–W4)

Scored 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. The predictions (9323f43) precede the mutant (dd10ec4)
and the library file (ef6affc). The writer is also the builder. **A non-author read is OWED.**

| id | measured | verdict |
|---|---|---|
| W1 | bf-076 (attempts/WitnessMut.lean: ret0 written at rsp0 + 8): `saltbuild EXIT=1`, exactly 1 error, counted in both orders. It is `:23:12`, where `decide` proved `S3.rd cpuM.mem layU.rsp0 = layU.ret0` false. The other 11 fields closed. | **HOLDS** |
| W2 | bf-077: `driverCall_u (m) : DriverCall layU [] m cpuU` closed with all 12 fields as stated. Axioms `[propext, Quot.sound]`. | **HOLDS** |
| W3 | bf-077: `u32_add_x86_run`'s printed statement has, as explicit hypotheses, exactly `inRange a = true`, the `Steps₂` run and `Atom.eval aR = some w`. lay, m, aR, σ' and w are implicit. Axioms `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| W4 | 2 builds (bf-076, bf-077). | **HOLDS** |

## What it settles
- **`u32_add_x86_concrete` and `u32_add_x86_concrete5` are not vacuous in their target-side hypotheses.** A concrete machine,
  `cpuU`, satisfies `DriverCall layU [] m cpuU` for every S2 memory m, and `rip = base0`. The memory part is three words written
  to an empty memory. The mutant shows `decide` checks those words: one word at the wrong address is decided false.
- **`u32_add_x86_run`** is the end-to-end statement with nothing assumed about the target. Its hypotheses are:
  - a in range;
  - a finishing source run of the lifted u32_add.
  It concludes that the answer is C's `a + 1u`, and that the x86 machine started at `cpuU` on `Pu a` (lowered at ilen 15,
  base 0x400000) reaches DONE with a related result, or OVF, or a declared RES exit.

## What this does NOT claim
- That a finishing source run exists for each a. The theorem is partial correctness of the run it is given.
- Which of DONE, OVF or RES occurs. The theorem allows all three: OVF is the bounded machine's out-of-resources exit, and RES
  is a declared exit.
- x86lean's own encoder. ilen 15 is padded.
