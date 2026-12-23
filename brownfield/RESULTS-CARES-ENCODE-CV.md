# RESULTS — STATUS-vir row 722 cares_encode stage 0b: the 1.11.0 writer's base and value ports (PREDICTIONS-CARES-ENCODE-CV, pinned 83313e0)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the two engine changes (each red first, every other
wrapper's `--check` 22 of 22 IDENTICAL after each) and the census on a dump moved out of the tree; the pin with the wrapper, the
reds tool and the engine (83313e0, 15:27:20); the four ports and the red written by the tools, each cmp-equal to the dump,
committed before any build (6c32751, 15:27:25); bf-445, then bf-446.

**All four ports GREEN at the FIRST build** (bf-445: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`, no warning in a
port): `EV.cares_p1_cv_value` and `EV.cares_p1_cv_value_tight` (the 1.11.0 writer's L2 values over its cap-var term) on the
three axioms. The 1.12.0 port's first build went red on `encW` (bf-433); this one did not, because the census found the same
collision before the pin and the engine qualified it.

| id | measured | verdict |
|---|---|---|
| EV1 | `ev_chain`, the length `example` (32) and `ev_default` close by `rfl` (no error in GreenCaresEncCv). | **HOLDS** |
| EV2 | `eEv'_eq` by `rfl`, [propext]. | **HOLDS** |
| EV3 | One build of `GreenCaresEncCvVT`, EXIT 0, 0 errors, no sorry; both values on [propext, Classical.choice, Quot.sound]; `git diff --name-only --diff-filter=MDR 83313e0..HEAD -- '*.lean' brownfield/tools/` lists 0 files. | **HOLDS** |
| EV4 | 1 build to green (≤ 2), 2 with the red (≤ 3), `ticket P2` each; `--check` 4 of 4 IDENTICAL after the builds; GreenCaresEncCv 1.4 s (source 4.3 s), -CvV1 3.7 s (< 60 s), -CvV2 2.5 s (source 2.3 s), -CvVT 4.1 s (source 3.8 s), each within 6×. | **HOLDS** |
| EV5 | bf-446 (audit): `saltbuild EXIT=1`, **TWO errors, both on eEv'_eq**: **:55:0** "Not a definitional equality", **:58:376** "Type mismatch"; 0 elsewhere. | **HOLDS** |
| EV6 | No MB, as pinned (the base holds no claim; V2/VT import the real base). | **HOLDS** (recorded) |

**6 of 6 HOLD.** Disclosed: bf-446 finished (3.3 s) before its registry write, so it was never registered (as bf-443 at this
head and bf-431 at the 170th). The pin's 13-uses count came from Python after a grep needle read 0 on the unqualified dump, where
the positive control proved the needle blind; the Python count's own control (the 1.12.0 port: 0 bare, 13 qualified) agrees.

**Next: stage 1 (TypedEv)**, the typed derivation by TypedS's checker, from TypedFv by counted replacements: len's slot is
`bits 32` here (the state's `bv32 ln`), every other line of the term is the 1.12.0 writer's (RESULTS-CARES-ENCODE-CV0 EC5).
