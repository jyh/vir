# PRICE — the oracle arm for musl's agent fix M2 (STATUS-vir row 884, found at row 883's re-measure)

Written 2026-12-07 by the 238th vir head on local branch `brownfield-layer`. No Lean. The only runs are `--counts`, which builds
and runs nothing. The form is PRICE-ORACLE-X86-2's arm M (row 868, RESULTS-ORACLE-MUSL). clang's x86-64 code, `-arch x86_64`
under Rosetta at -O0 and -O2 with ASan, is compared on each input with the value a GROUNDED x86 theorem proves our compiled
code returns. Arm O1's limits stand: Rosetta translates and is not an x86-64 processor; the outputs are a corpus, not a
simulation; nothing is compared outside the theorem's domain.

## What is missing (brownfield/logs/o111-state-bef3a7b6.out, row 883)
There are 10 RESULTS-ORACLE files. RESULTS-ORACLE-MUSL builds v1.1.1 (as `dn_v1`) and v1.1.2 (as `dn_v2`) only. Its `OM2`
is the clamp-256 CONTROL, not the agent fix. Since that arm ran, rows 875–877 proved M2 through x86: `dnM2_x86j_value` and
`dnM2_x86j_out`, both GROUNDED, the walk reaching `done` at D4. **M2 is the one program proved through x86 with no arm.**

## The arm: tools/musl_m2_oracle_x86.py (written here; it reuses, never copies)
- **The value proved:** M2's spec `dnSpecM2` at the fuel `dnBoundM2` (Brownfield/DnSpecM2.lean). `walkM2_ends` proves that
  fuel always enough. The Python mirror is dn_spec.py's `specM2`/`boundM2`; `dn_spec --nativeM2` checked it against the
  native object at row 864: logs/m864-nativeM2.out, "0 of 616 differ".
- **The population:** musl_fix_candidates.py's `cases` (dn_census's 611 + its EXTRA 5 = 616), the population the mirror was
  checked on. The domain is DnClaim's premises (musl_oracle_x86.in_domain). The tool refuses unless dn_expand_m2.c is
  `musl_fix_candidates.patched(M2)`, the check row 864's `rowsM2` makes.
- **The builds:** musl's arm, with M2 in v1.1.2's place. dn_native.c + dn_expand.c as `dn_v1` (v1.1.1, kept for OM3's
  witnesses) + dn_expand_m2.c as `dn_v2`. N arm64 -O0, A x86_64 -O0, B x86_64 -O2, each with ASan and
  -fno-omit-frame-pointer.
- **The control (OM2):** the mirror with v1.1.1's pointer bound put back (`noself`, dn_spec's own mutant). Its disagreements
  with the run must be EXACTLY the cases where `specM2` and `specM2`-noself differ at `boundM2`, computed from the population
  before any run.
- **OM3:** v1.1.1's T1 (the overflow) and T2 (the hang) on the same build, as in musl's arm.

## The counts, derived before any run (`python3 -I tools/musl_m2_oracle_x86.py --counts`, at this pin)
- 616 cases (TARGETED 11 + POPULATION 600 + EXTRA 5), all 616 in DnClaim's domain. On none does `specM2` at `boundM2` fail to
  end (the tool refuses otherwise).
- The noself control must disagree on exactly **25**: 21 population cases, T2, T11, X2 and X4.
  **Second axis:** row 864's run of `dn_spec --nativeM2 --mutant noself` on the native object, scored by musl_fix_candidates'
  K-room model (logs/m864-nativeM2-noself.out), read "25 of 616 differ", and its first twelve names are these.

## The price
One registered run. v1.1.2's arm took about a minute on the same population size (RESULTS-ORACLE-MUSL: fired 06:16, landed
06:17), so this one is priced at 1–5 min. No Lean and no lock. Predictions pinned beside this page.
