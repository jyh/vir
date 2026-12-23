# STATUS-vir row 552: D6's VALUE spec against the NATIVE C — predictions, pinned BEFORE any harness run

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`, after row 548 (RESULTS-SUDO-D6-VALUE-2 68bc0c4,
RESULTS-SUDO-D6-REDS 6c213af). **When this file is committed:** no native D6 harness has been built or run.

## Why
`unesc_packed_value` is proved about T's TERM, and T is untrusted. The claim reaches the C program only through T. This row checks
the claim's SPEC directly against the C (`object-SUDO/unescape_packed_fixed.c`, unchanged), compiled natively at -O0 with ASan, over
a generated population. The spec is the Lean definitions read in Python: `Seg`'s zs = the first k zero offsets; `joinS` = each
argument's `unesc` and then a space; `vOfP` and `hOfP` (GreenUnescD6V2 :22-34); `unesc` and `isSp` (GreenUnescV1).

## The instruments (written before the run; no expected value typed)
- `object-SUDO/main_d6.c`: a BATCH harness. For each case it reads k, size and from's bytes (hex) from stdin. It mallocs from at
  exactly Lf bytes and user_args at exactly size bytes (pre-filled with 0xAA, the spec's fu), then calls `unescape_packed` once and
  prints `R <i> UA|NULL|OTHER <hex of all size bytes of user_args>`.
- `tools/sudo_d6_native.py`:
  - builds p2 (`unescape_packed_fixed.c`) and p1 (`unescape_packed.c`) with `clang -fsanitize=address -O0 -g`, into a scratch dir
    under ~/bench-dry;
  - generates the population: k = 1 (every argument of length 0-3), k = 2 (each of length 0-2) and k = 3 (each of length 0-1), over
    the alphabet {97, 92, 32, 9, 13, 8, 14, 128, 255} (a letter, the backslash, space, the isspace boundaries 9/13 and their
    neighbours 8/14, and two high bytes), with size ∈ {0, |S| − 1, |S|, |S| + 1}, deduplicated;
  - runs p2 in ONE process over all cases and compares each line with the spec;
  - runs p1 and p2 on DI4's V1, V2 and V3 (SudoWitD6.lean's source, sudo_d6_witness.py's W) one process each, and classifies ASan's
    first report as run_asan_sudo.py does (READ|WRITE, size, region + offset, from the run's own RANGES line).

## Predictions
| id | prediction |
|---|---|
| DN1 | **p2 native matches the spec on EVERY case.** That is the result (UA iff \|S\| ≤ D) and all `size` cells of user_args: S with its last byte NUL, then 0xAA; or S's first D bytes. There are **0 ASan reports** and the batch exits 0. The population is about 40,400 cases (10,101 inputs times about 4 sizes); the generator prints N. |
| DN2 | **The spec mutants are caught,** each with > 0 mismatches on the same native output: (a) hOfP's success arm without the NUL (S whole); (b) the split moved to \|S\| < D; (c) `unesc` keeping every backslash. The unmutated spec gives 0. |
| DN3 | **p1 and p2 natively on DI4's witnesses:** p1 on V2 reports a WRITE of size 1 at user_args+4. p1 on V1 reports a READ of size 1 at from+4. p1 on V3 gives a RESULT. p2 gives a RESULT on all three, equal to the spec. These are the same cells as T's interpreter (logs/t548-witness.out) and the Lean stuck states (RefuteUnescD6). |
| DN4 | **Coverage, printed by the generator:** every alphabet byte appears at the last position of some argument (a trailing backslash among them), and each of the four size choices occurs. Each k ∈ {1, 2, 3} has both UA and NULL cases. |
| DN5 | **Size:** one C file (≤ 70 lines) and one Python file (≤ 220 lines). No Lean, no T change, no library line. Each run uses one process at a time, with the RSS cap shown to bind first. |

**What would show this file wrong:** a mismatch on DN1; an ASan report from p2; a spec mutant with 0 mismatches; a p1 report at
another cell than DN3's; a row edited after the first run.
