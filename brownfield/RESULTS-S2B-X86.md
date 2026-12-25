# RESULTS — STATUS-vir row 579: S3's B variants for crc32's x86 edge (PREDICTIONS-S2B-X86, pinned at 1b8aff9)

Scored by the 129th vir head on local branch `brownfield-layer`.

**The pin's condition held:** bf-247 read `saltbuild EXIT=0` and TH1 HOLDS (RESULTS-S2B-THIN). The pin is NOT void.

The object was generated at c2c1ce1 (mk_s3b_thin.py, rc 0; the four files byte-equal to the pin's scratch dry run) and committed
before its first build.

| id | verdict | receipt |
|---|---|---|
| X1 | **HOLDS** | The generator's output: `TOTAL kept=14 in 4 modules; VIRC.B rewrites=31 over 12 names`. It wrote Sem3 13,408 B, Cross3 6,789, Proved 6,420 and NoFault 3,174, committed at c2c1ce1 before bf-249. |
| X2 | **HOLDS** | bf-249 (attempts/S3TProbe.lean, importing Brownfield.S3T.Proved), `saltbuild EXIT=0` at its FIRST build, 0 errors in both orders, 0 sorry. The four S3T modules were built in it. `git log c2c1ce1..HEAD` and `git diff` on Brownfield/S3T: nothing. |
| X3 | **HOLDS** | S3TCOUNT `s3-modules=18 constants=28 leaks=0 B-using=16 twin-dep=16 twin-dep-without-B=0 orig-dependent=149`. All 28 `S3T` lines read `leak=0`. `PLANT xPlant leak=2`. The instrument was checked separately (below). |
| X4 | **HOLDS** | `X86 B.EnvRel=true EnvRel=false B.VRel=true VRel=false HasTypeB=true HasType₂=false`, exactly as pinned. |
| X5 | **HOLDS** | `twin-dep-without-B=0`. All 14 kept names read exactly `S3T S3.B.<name> twin=dep B=1 leak=0`. The axioms of S3.B.compile_x86_proved and S3.B.word_no_fault are `[propext, Classical.choice, Quot.sound]`. |

## X3's instrument: why `orig-dependent=149` is below bf-247's 154
A closure over the five VIRC originals PLUS every S3 module cannot be smaller than one over the five alone, so either
enumeration could have been wrong. Checked as bf-252 (attempts/S3TProbeIdx.lean, `saltbuild EXIT=0`):
- `IDXCHK moduleNames=2204 moduleData=2204 position-vs-getModuleIdx mismatches=0`: the positional enumeration is sound.
- `IDXABSENT VIRC.NoOvf` and `IDXABSENT VIRC.NoOvfSrc`: S3.Proved's closure reaches Sim2, S2 and Compose only. bf-249's ORIG
  covered 3 of the 5 VIRC modules, and the two absent ones were skipped silently.
- `IDXCOUNT … dep-pos=149 dep-idx=149 dep-virc-only=133`. bf-246's dependents by file are Sim2 125, S2 6, NoOvf 19, Compose 2
  and NoOvfSrc 2, so 154 − 21 = 133. Then 149 − 133 = 16 S3 dependents, which is bf-249's `twin-dep=16` (14 kept theorems and
  2 auxiliaries).
- `IDXLEAK s3t-constants=28 leaks-under-idx=0`.
- No constant can use what its environment lacks, so X3's zero stands.
- **Slip (mine), disclosed:** bf-251, the check's first run, died at its own `throwError` on the absent VIRC.NoOvf
  (`saltbuild EXIT=1`, one error at line 38). Absent modules are now named and skipped (09aaa57 → a76b8aa), and bf-252
  is that run. bf-251 was also not registered as an executor.

## The other S3T lines
- 3 read `twin=ind` and 9 `twin=none`. They are auxiliaries, as in RESULTS-S2B-THIN.
- All 28 read `leak=0`.

## Reading
- **Row 579 is DONE.** S3.B.compile_x86_proved is stated over VIRC.B.EnvRel and VIRC.B.VRel, with a HasTypeB premise. It is built
  beside S3.Proved itself, from 14 theorems and 31 rewrites. No proof was edited.
- Need3, Step3 and Sim3 needed nothing: their SRel mentions are in proofs, and their statements are shared.
