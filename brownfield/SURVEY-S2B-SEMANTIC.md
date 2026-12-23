# SURVEY — compile_refines_noovf's four SEMANTIC premises for crc32_z's S2B instance (STATUS-vir row 573)

Written 2026-12-01 by the 127th vir head on local branch `brownfield-layer` (head 0381f59 when written). **A SURVEY, not a scored
census.** It was written before any prediction for row 573 was pinned, so nothing here is a verdict. Counts are derived by a
tool or by `grep -o -F … | wc -l`, and each zero has a positive control beside it. It prices the row and names its first probe.

The subject is row 569's B copy, `VIRC.compile_refines_noovf` (Brownfield/S2B/NoOvfSrcB.lean:318), at
`Γ₀ = [tcap, tcap]`, `Δ₀ = [true, true]`, `e = eTy crc len`, `τ = bits 64`, `vs = [cap g, cap b]`. Rows 570–571 hold its type
and static premises. Four premises remain:
- `he : EnvRel T lay σ Γ₀ (vs.map valOf) ρw₀`
- `hl : Layout σ lay`
- `hm : MemRel lay σ m`
- `hsrc : SrcInRange (instL 0 vs e, σ)`

## 1. EnvRel: an instantiation (new, about 6 lines)
`EnvRel` (compiler/VIRC/Sim2.lean:189) is a list of `VRel`s. A cap's `VRel.cap` needs only `σ.R.lookup p = some n`, and its
words are `[lay p, n]`. K7's `envRel_cap1` (k7/K7/Router.lean:23) builds the one-cap case, and S3's Entry.lean:77 has a copy.
- **crc32:** two `EnvRel.cons` of `VRel.cap`, from `σ.R.lookup g = some 256` and `σ.R.lookup b = some Lb`.
  `ρw₀ = [lay g, 256, lay b, Lb]`, in Γ₀'s order (index 0 is CAP_crc_table, closed by g in cv_link).
- **It cannot be imported.** k5 and k7 build against the PRE-LAYER compiler at 859bce8 (ERRATA-MODINT E1), so they cannot sit in
  one lake workspace with brownfield, which needs the layer (crc32's term has 90 `.letOp (.m …)`). The lemma is written fresh.

## 2. Layout and MemRel: one generic lemma, PORTED (77 lines, 0 new proof)
`K5.loader_ok` (k5/K5/Loader.lean:51) is generic and names no program. For ANY store with `σ.WF`, `Placed σ` (every region in
[0, 2⁶⁰)) and `CellsInR σ` (every live cell an in-range int), it gives `Layout σ scaleLay ∧ MemRel scaleLay σ (scaleMem σ)`.
K7's router took exactly these three as hypotheses (`router_refines`, Router.lean:30).
- **It cannot be imported** (§1's reason), so it is PORTED: the file is copied by a script into the brownfield namespace, and
  nothing is retyped.
- **Why the port should need 0 edits:** what it depends on did not move with the layer. `git log 859bce8..HEAD` reads **0**
  commits for each of compiler/VIRC/Layout.lean, NoOvfSrc.lean, Converse.lean, S1.lean, l2/VIRL2/Step2.lean and Logic.lean. The
  control is the same command on compiler/VIRC/Sim.lean, which reads **1**.
- **For crc32, the three premises become the instance's hypotheses**, as they were for the router. `Placed` also supplies the
  bound that §3 needs: `0 ≤ b` and `b + Lb ≤ 2⁶⁰`, so `Lb ≤ 2⁶⁰`.

## 3. SrcInRange: the real proof, in two parts
`SrcInRange S₀ := ∀ S, Steps₂ S₀ S → Tm.HeadInR S.1` (NoOvfSrc.lean:47). Every `.prim` sub-atom of the next-evaluated atoms must
give an in-range result if its result is an int. Constants are `True`, and so are bool results.

### 3.0 What it asks of crc32's term (tools/census_crc32_adds.py, over Brownfield/TL_crc32_cv.lean)
- **Prims:** `.prim .add` 46, `.prim .eq` 9 and `.prim .not` 1. Only the adds give ints. The positive control is that all 56
  are found by the same `-o -F` count.
- **The 46 adds** form 18 outermost add atoms, and the tool's sum check is 46.
  - **9 table-index atoms**, `0 + var` (depth 1). Their var is bound by a `.m (.toIntS .w64)` of `x & 255`. GreenCrc32's
    `and255` (CS3) already proves `0 ≤ 0 + toInt (x &&& 255) < 256`.
  - **9 buffer-offset atoms**, chains on the state's offset field `o`. Their depths are 1, 1, 2, 3, 4, 5, 6, 7 and 8, so the
    largest is `o + 8`.
  - The invariant c3/c6 already carry gives each atom a bound: `0 ≤ o` and `o + la = len ≤ Lb`. The DO8 block runs only when
    `8 ≤ la`, and the tail byte only when `1 ≤ la`. So `o + 8 ≤ Lb ≤ 2⁶⁰ < 2⁶³`.
  - **Reading:** the arithmetic content is two facts, both already in the tree. The cost is the plumbing.
- **Memory:** `.letOp .load` 18, `.store` 0, `.alloc` 0, `.free` 0, and `.letOp (.m` 90 (the control: 18 + 90 = 108, the
  file's whole `.letOp` count). **No crc32 step changes the store**, so σ is FIXED along every run.

### 3.1 Part (a): SrcInRange over `eCv'` (the term the L2 proofs are about). Three routes
- **(R-WALK)** K5's checked runner (`srcInRange_step`, Checked.lean:122), driven by K7's `ws` macro, simps `stepFn₂` one step at a
  time (RouterAll.lean:22–30).
  - It has worked on the router, a bounded run with 4,000,000 heartbeats.
  - crc32's run loops, so it would need a `dispatch`/`enter` analogue to avoid substituting the 16 KB chain at each jump.
  - It would also need a simp evaluation of the layer's `MOp.apply` on symbolic BitVecs, which no walk has done yet.
  - It needs a port of Checked.lean (149 lines; its last 12 import VIRDeflate and are dropped).
- **(R-TRIPLE)** A Triple that carries a fourth clause, `SrcInRange` on every frame. Every rule the stepper uses is lifted:
  `pure_step_rule`, `letOp_rule`, `op_frame`, `pre_conseq`, `pre_pure`, and the derived `ldL`/`ldR`/`mopR`/`letRet`/`ite`/`enter`.
  It covers programs that store, which crc32 does not need. It is the largest.
- **(R-STEP, recommended)** Because σ is fixed (§3.0), one generic rule does it:
  `SrcInRange (e, σ) ⇐ HeadInR e ∧ (∀ c, Step₂ (e, σ) c → c = (e', σ)) ∧ SrcInRange (e', σ)`.
  - Instances follow for each step kind crc32 takes:
    - ite true/false, letRet and the fix application: their determinism lemmas exist (Green.lean:18–30, `det_ite`, `det_app`,
      `det_letRet`);
    - a layer op, and a load from either region under σ-hypotheses (`σ.R.lookup`, and `σ.H.lookup (p + j) = some (f j)`): these
      determinism lemmas are new.
  - `dispatchR`/`enterR`/`jumpR` follow Stepper.lean's proofs line for line.
  - A stepper `vrunR` is vstepC with these rules. The HeadInR side goal is `simp [Tm.HeadInR, Atom.InR₂, …]` plus `omega` (the
    offset bound) or `and255`.
  - The crc32 proof is then c0, c3, c6, c8 and c9 (GreenCrc32.lean:76–131, 56 lines) over FatCv, with the same inductions.
    **The hypothesis to test is that their tactic text re-runs under renames** (TC→SRC, goC→goR, jC→jR, vrunC→vrunR), with
    edits only where `omega` needs `Lb ≤ 2⁶⁰`.
  - Its limit: a program that stores (strlcpy, sudo) needs R-TRIPLE instead.

### 3.2 Part (b): from `eCv'` to the typed instance `instL 0 vs (eTy crc len)` (generic, new)
`hsrc` is about the typed instance, and the L2 proofs are about `eCv'` (tunit annotations). Row 572 met the same gap for the value
and crossed it through S1. `SrcInRange` needs every intermediate configuration, not just the return, so it needs the forward
simulation:
1. `inRangeRun_of_src` (NoOvfSrc.lean:293) turns `SrcInRange (eCv', σ)` into `InRangeRun (.run (lowerT eCv') [] [], σ)`. The Match
   comes from `lowerT_rel` (Sim.lean:112) with `vs = []`.
2. `lowerT eCv' = lowerT (instL 0 vs (eTy …))` holds by `rfl` (row 572's `cv_lowerT_link`), so the two IR runs are ONE run.
3. A source config reachable from the typed instance is Matched by a reachable IR state. This is S1's `sim_step` (S1.lean:88),
   then `normalize` (S1.lean:56) to a NotLet code.
4. `Match I S ∧ StepInR I → HeadInR S.1` is the CONVERSE of `match_stepInR` (NoOvfSrc.lean:88). It needs an `ARel` converse
   (mirroring `ARel.inR`, NoOvfSrc.lean:57–81) and `valOf_inR`'s converse.
- Steps 3 and 4 are new. They are generic: they cross between ANY two closed terms with one `lowerT`, so every brownfield
  program on the S2B route reuses them.

## 4. The price (estimates, not measurements) and the first probe
| piece | form | lines | builds |
|---|---|---|---|
| §1 envRel_cap2 | new | 6–12 | with §2 |
| §2 loader_ok | port by script | 77 (0 edits) | 1–2 |
| §3.1 R-STEP rules + vrunR | new, generic | 120–200 | 2–5 |
| §3.1 SR blocks for crc32 | copy of c0–c9's text | 60–100 | 2–6 |
| §3.2 transfer | new, generic | 80–140 | 2–6 |
| the instance theorem (compile_refines_noovf + cv_value_typed) | new | 25–50 | 1–3 |
| **total** | | **370–580** | **8–22** |

**The first probe (the next pin): §1 and §2 together.** That means `envRel_cap2` and the ported `loader_ok` built as one target,
plus a check that instantiates compile_refines_noovf with `he`, `hl` and `hm` discharged and `hsrc` left as the theorem's
hypothesis. It tests §2's "0 edits" and the Γ₀ order of §1 at no risk to the larger pieces. §3.1's R-STEP rules come next, then
§3.2.

## Limits
- §3.0's arithmetic reading is a text census. Which add atoms the run evaluates in which block was read from the term's shape and
  GreenCrc32's invariant. It was not traced.
- §3.1's comparison of routes is by reading. Only the probes can price R-STEP's re-run hypothesis.
- §3.2 assumes `lowerT_rel` applies to `eCv'` at `n = 0` with `Tm.wfB 0` and `Tm.fnOk`. Neither was checked for `eCv'` here: row
  571 checked them for `eTy`.
- S3 (SURVEY-S2B-TYPING §4 (iii)) is not priced here.
