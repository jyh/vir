# PREDICTIONS — STATUS-vir row 737: T's opt-in `--movechk-formed` (adler F1's residue for new intakes)

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE any change to T (tools/llvm2s1.py) and before
selftest arm A26 exists. Template: row 730 (PREDICTIONS-T-POISONJOIN, 6/6). The Lean probe's object is fixed in a dated addendum
after T's change and before the probe is built; the predictions here do not move.

## Measured before the pin (committed with it; tools/t_moveform_measure.py → logs/t-moveform-before.out)
- **F1 as PRICE-T-TRUST ADDENDUM 3 states it is narrower than stated.** Thirteen fixtures (probes/movechk_formed/, CMD.txt names
  each and its C status) at the hardened intake flags (`--layer --no-default --movechk --cap-var --poison-join`, and with
  `--movechk-join`): a pointer formed out of [0, 16] and brought back in registers (`*(p + 20 - 19)`, `*(p - 1 + 1)`) is REFUSED
  ("a GEP of a GEP"), as RESULTS-T-MOVECHK says; compared with a pointer (`(p + 20) > (p + 16)`), REFUSED ("a pointer used as a
  value"); stored into a second slot (`q = p + 20; *(q - 19)`), PROBED (faults at 19: row 708's cross move).
- **Three escapes are accepted with no check, the residue:** `(p + 20) - p` returns 20 (`ptrtoint` into a difference); `return p
  + 20` returns `pair (bool true) 20` (`ret ptr`); `(p + 20) != 0` returns 1 (a null compare, folded by C2). Each `_edge` twin
  (16, defined in C) returns its defined value.
- A code read of T's every acceptance of a `ptr` operand (eight sites): load and store addresses (the access checks [0, L)), a
  store into a moving slot (`--movechk` probes it) or any other slot (a region base only), a gep base (one index only), and the
  three escapes above; `val()` refuses every other use. So the three are the whole population IN THIS READ (a text read, not a
  proof about T).
- In the 25 objects, every `ptrtoint` operand (7 files have one) is a pointer LOADED from a slot (read at the IR for cares_encode,
  strlcpy and unescape_one_fixed), already probed at its store under `--movechk`; none is a register-formed gep.

## The change (one file: tools/llvm2s1.py)
`--movechk-formed` / `movechk_formed=True`, OFF by default and independent of `--movechk` (the hardened intake passes both): T
records the SSA names a `getelementptr` defines; at a `ptrtoint`, a `ret ptr` or an `icmp … null` whose operand is one of them
and whose offset atom o is not the literal 0, it emits the store probe's statement at (cap, o − 1) when o ≠ 0 (the join form under
`--movechk-join`, else the `ite` form; labels `mf<i>_<block>`). `info['movechk_formed']` and one header line appear only when a
probe was emitted; the usage text names the flag in the hardened mode. Selftest arm A26 drives the fixtures.

## Predictions
| id | prediction |
|---|---|
| MF1 | A26, written first and run on the UNCHANGED T: `llvm2s1 selftest: 1 arms failed` (A26 only); after the change: `0 arms failed`. |
| MF2 | A26's checks after the change, in every mode where the flag-off T accepts a fixture: with the flag, `mc_fdiff`, `mc_fret` and `mc_fnull` stick at `load index fault p=0 i=19`; their `_edge` twins return what they return without the flag; without the flag every fixture's outcome is unchanged; the six refused fixtures stay refused with the flag; `mc_fslot` faults at 19 either way under `--movechk`. |
| MF3 | `tools/t_unchanged.py` old T (this pin) vs new, the flag OFF: `differ 0`. Control, `--new-kw movechk_formed=True`: runs differ, and the files that differ are EXACTLY six: probes/movechk_formed/mc_{fdiff,fdiff_edge,fret,fret_edge,fnull,fnull_edge}.O0.ll; **no object file**. |
| MF4 | Over the 25 object `.ll` files at the hardened flags (both movechk forms) with and without `--movechk-formed`: the same 20 ACCEPTED and 5 REJECTED, and every accepted term byte-identical with and without the flag (the residue is absent from the objects). |
| MF5 | **Backwards reds:** three one-site mutants of the new T (the probe disabled at `ptrtoint`, at `ret`, at `icmp null`), each in a scratch mirror: each makes A26 FAIL on exactly its own fixture (mc_fdiff, mc_fret, mc_fnull respectively) and on no other. |
| MF6 | The S2-B checker (Lean, audit; the object fixed in the addendum): on T's own term for `mc_fdiff` at the hardened flags + `--movechk-formed` (one cap, a `bits 32` result: TypedKv's `Γk` and `kvTr`), `(wfB 1, fnOk, ok2, wfB 0, checkT)` = `(true, true, true, false, true)`: the formed probe types. |
| MF7 | Budget ≤ 3 logs at P2. Among files that existed before this pin, `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists exactly `brownfield/tools/llvm2s1.py`. |

## What would show this file wrong
a fourth accepted escape of a formed pointer (a fixture T accepts with no probe under the flag); an object whose term the flag
changes (then the residue was live in the corpus: a finding about the existing proofs); a probe that refuses a program; a typing
refusal of the probe statement.

## ADDENDUM 1 — the change's readings, MF6's object (2026-12-05 12:08 PST, before the Lean probe is built)
- The change is in tools/llvm2s1.py only (42 lines in, 8 out: the signature, `formed`/`fprobed`/`fprobe`, the three sites,
  info, header, CLI, usage). Readings, each in a committed log: selftest `0 arms failed` (logs/t-selftest-A26-green.out);
  t_unchanged flag off `files 77, runs 4928, differ 0`, flag on `differ 320` in six files (logs/t-unchanged-moveform{,-on}.out);
  tools/t_moveform_accept.py `accepted pairs identical 40, bad 0` (logs/t-moveform-accept.out); tools/t_moveform_mutants.py, one
  line per mutant (logs/t-moveform-mutants.out). Scored in RESULTS-T-MOVEFORM.
- **MF6's object:** attempts/MoveFormedProbe.lean, written by tools/mk_moveform_probe.py from T's printed files for mc_fdiff at
  the hardened flags with `--movechk-formed` (`tl_mc_fdiff_mf`, `info['movechk_formed'] = ['add.ptr']`, the probe in the `ite`
  form) and without (`tl_mc_fdiff_mc`, the control); tools/open_census.py 0 findings. Its two `#eval`s are the reading; MF6 is
  the first. No prediction moves.
