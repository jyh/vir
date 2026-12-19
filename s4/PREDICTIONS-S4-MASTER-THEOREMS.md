# PREDICTIONS — the theorems of S4 at this tree's compiler

Pinned 2026-12-19, off c062b1f3, before any module of the new project `km/` is built.

**Why.** Every page of S4 has the limit "it is about the compiler at 859bce8b, which `k7/` pins". `s4-master.sh` compares the bytes that the
two compilers emit, and they are equal. That is a test of three programs. This row elaborates the theorems themselves over the compiler,
the language and the S3 proofs as they are in this tree.

## What was known when this was pinned
**Read:** the imports of K7.DeflateRoom, DriverKS, RouterEntry, TiedK, TiedProvedK and VIRDeflate.Bytes, at 859bce8b and here. 147 modules there,
153 here. The 6 new ones and the 28 that differ are all in `l2/`, `compiler/` and `s3/`. `k5/`, `k7/`, `l3/`, `deflate/` and `bridge/` are the same text.
What was added is the fixed-width layer: one base type, one constant, one operator form in the language, one code form in the compiler.
**Not known:** whether an unchanged file that goes through all forms of the language still elaborates. `K7/RoomRun.lean` was written with that in mind.

## The design
`km/` is a project with no theorem of its own. Its root requires the nine packages of this tree by path. A root's require should win over the pins
inside `k5/`, `k7/`, `l3/` and `deflate/`. A probe, `km/Probe.lean`, asks for `VIRC.WCode.mop`, the form that only this tree's compiler has.
Then `s4/RouterAt.lean` and `s4/DeflateAt.lean` are elaborated in `km/` as they are.

## Predictions
- **KM1.** The probe elaborates in `km/`, and fails in `k7/` with an unknown constant. So `km/` really has this tree's compiler.
- **KM2.** At most two files need an edit, and they are among `k5/K5/Checked.lean` and `k5/K5/RunShape.lean`, which go through the language's forms. No file
  of `k7/`, `l3/` or `deflate/` does. An edited file must still build at 859bce8b.
- **KM3.** No statement changes. `S4D.deflate_room`, `S4D.never_out`, and the theorems of `RouterAt.lean` depend on no axiom outside propext,
  Classical.choice and Quot.sound.
- **KM4.** The kernel counts the same 14,173 instructions, and the 2,048 runs pass as they are.
- **KM5.** The whole build, every package from nothing but mathlib and x86lean, takes less than 45 minutes.

## Controls
| id | the change | what must happen |
|---|---|---|
| KX1 | the probe in `k7/` | red: unknown constant |
| KX2 | in `km/`, `K7.noCall (.mop q os k) = false` by `rfl`, and the same with `= true` | the first is green, the second red: K7's definitions are over this tree's compiler, and the new form counts as a call |

If a file cannot be built here, that file is the finding, and the page will name it.
