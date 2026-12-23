# PREDICTIONS-TAILCALL: `tail_call` under half its heartbeat limit (STATUS-vir row 1006), pinned before the change

Written 2026-12-19 by the 301st head, after the measurement (55934bff): `tail_call` (Brownfield/WrapRun.lean:18) uses 199,911 of 200,000 heartbeats
in elaboration (hb_tailcall's copy; hb_profile's, bf-1196: 199,826); about 198,400 are the unification of `st3 : (execL C tailL s2).stopped = false`
with the first conjunct of the goal after `rw [split, e4]` (bf-1201: `st3` given by sorry 1,508, `st3` alone 199,666), a defeq that unfolds
`execL` under the projection.

## The change, one line (WrapRun.lean:44)
`refine ⟨st3, rfl, ?_, ?_, fun r a b => ?_⟩` becomes `refine ⟨by dsimp only; exact st3, rfl, ?_, ?_, fun r a b => ?_⟩`: `dsimp only` reduces the
projection of `stepP_callA`'s structure update to `(execL C tailL s2).stopped`, so `st3` is met syntactically. Nothing else in the tree changes.

## Predictions
| id | prediction |
|---|---|
| TC1 | One build of `Brownfield.WrapWit` (which rebuilds WrapRun and every Wrap file above it): EXIT=0, 0 errors in both orders, at the first build |
| TC2 | `tail_call`'s statement byte-equal (git diff touches line 44 only); `#print axioms` of `tail_call`, `wrap_run`, `crc32_wrapped`, `crc32_wrapped_at` and `crc32_wrapped_ab` the same lines as before (bf-1188's) |
| TC3 | `tools/hb_profile.py --skip-kernel` over WrapRun: `tail_call` under 100,000 heartbeats (expected under 5,000); `wrap_run` and `putN_zero` as in bf-1196 (5,177 and 18), within 1 % |
| TC4 | A control in the same profile run's terms: hb_tailcall's FULL copy (the old line) still near 199,900, so the saving is the line's |
What changes elsewhere: tools/mk_wrap_reds.py's WX0s/WX1 copy WrapRun's whole body, so WrapReds3.lean (addendum 4's file) no longer regenerates
byte for byte from the new library; it stays committed as the snapshot it was. WrapReds4.lean (wrap_run alone) regenerates unchanged.
What would show this wrong: a red at line 44 (dsimp leaves another form); any other error; an axiom line that moves; a reading at or above 100,000.

## Addendum 1 (301st head, 17:5x PST): TC1 FALSIFIED at bf-1202; the line again, pinned before its build
bf-1202 (one build of Brownfield.WrapWit): EXIT=1, one error, WrapRun.lean:44:13 "`dsimp` made no progress", the red this page named as what would
show it wrong. The cause: `Cpu.stopped` is not a field but a definition, `s.ms.isSome` (x86lean X86/State.lean:121), so `dsimp only` has no
projection to reduce. The new line: `refine ⟨by dsimp only [Cpu.stopped]; exact st3, rfl, ?_, ?_, fun r a b => ?_⟩`: the unfolding exposes
`.ms` of the structure update, which reduces to `(execL C tailL s2).ms`, and `st3` then needs only `Cpu.stopped` unfolded on its own side.
TC1 to TC4 as above, for a build bf-1203 at this line.

## Scored (301st head, after bf-1203 to bf-1205)
| id | verdict | measured |
|---|---|---|
| TC1 | FALSIFIED at bf-1202 (addendum 1); **HOLDS** at bf-1203 | one build of Brownfield.WrapWit: EXIT=0, 0 errors in both orders |
| TC2 | **HOLDS** | `git diff` touches line 44 only; the axiom lines of `tail_call`, `wrap_run`, `crc32_wrapped`, `crc32_wrapped_at`, `crc32_wrapped_ab` in bf-1203 equal bf-1188's, each [propext, Classical.choice, Quot.sound] |
| TC3 | **HOLDS** | bf-1204 (hb_profile --skip-kernel over WrapRun, attempts/HbWrapRun2.lean): `tail_call` 1,524 (was 199,826), `wrap_run` 5,176 (was 5,177), `putN_zero` 18 |
| TC4 | **HOLDS** | bf-1205, the committed old-line copy (attempts/HbTailCall4.lean) rebuilt in the same state: FULL 199,911, `st3` by sorry 1,508, `st3` alone 199,666, as at bf-1201 |
WrapReds3.lean (addendum 4's file) no longer regenerates byte for byte (4 lines: its two copies of line 44), as pinned; the files of addenda 2, 3
and 5 do. `tail_call` now sits at 0.8 % of its limit, and its copies no longer need slicing to survive a longer name.
