# PREDICTIONS — STATUS-vir row 588, stage 0b: adler32_z's green port onto its `--cap-var` term, closed by its ONE cap

Pinned 2026-12-02 by the 132nd vir head on local branch `brownfield-layer`. It is pinned BEFORE any of the five Lean files below
exists in the tree and before any build for them. Stage 0a (RESULTS-ADLER-CV0) produced the term (TL_adler_cv.lean, Γ₀ = [CAP_buf])
and its probe (AdlerCvProbe.lean, which defines `eAv`). This is row 586 stage 0b's move (RESULTS-SUDO-D6-CV), applied to adler's
five files: safety (row 530, `adler_safe`) and the value (row 534, `adler_value`).

## The object
- **The sources are row 536's MC files**, GreenAdlerMC and GreenAdlerV1MC … GreenAdlerV4MC (namespace `Brownfield.MC`, over
  TL_adler_mc), not GreenAdler … GreenAdlerV4 (namespace `Brownfield`, over TL_adler), which STATUS row 588 and RESULTS-ADLER-CV0
  named. Why:
  - **The statements are the same text.** Row 536 made the MC files from GreenAdler … V4 by tools/movechk_port.sed and nothing else,
    plus one split. The renamed diff of GreenAdlerMC against GreenAdler is the import, b18body (9 lines) and its two uses in b18;
    V1MC … V4MC differ from V1 … V4 in 0 lines after the same renaming.
  - **b18's DO16 trip is already its own declaration there.** Row 536's bf-125 timed out on b18's two trips inline with the movechk
    probe; the cure was b18body, one trip per declaration. GreenAdler still runs both trips inline in b18, and `--cap-var` adds 16
    letE to every trip, so porting it would re-run a known timeout.
  - **The engine takes `namespace Brownfield.<ns>`;** the plain files are in `Brownfield` itself, so they would need an engine change.
  - **The terms differ only where the proof is generic.** TL_adler_mc is TL_adler plus the probe on `buf += 16`; TL_adler_cv is
    TL_adler plus 35 letE. The tactic text (`vrun`/`vrunV` per block, `jA` per jump) names neither.
  - The cost: b18body's docstring, carried verbatim, says "now with its probe", which TL_adler_cv does not have. It is the one MC
    sentence in the carried text (by `grep -i 'probe\|movechk'` over the five sources).
- **tools/mk_adler_cv.py** (committed with this pin) is the config wrapper for tools/cv_port.py. It writes GreenAdlerCv and
  GreenAdlerCvV1 … GreenAdlerCvV4 (namespace `Brownfield.AV`, beside the probe's `eAv`). Nothing is typed into a proof:
  - an item is CARRIED iff its code names T's term or a carried item (a fixpoint over the five files);
  - every other declaration is the source's own, opened from `Brownfield.MC` by name;
  - carried text gets exactly 18 named renames (tl_adler_mc_body→tl_adler_cv_body, DlA→DlAv, FatA→FatAv, FatA_subst→FatAv_subst,
    ad_chain→av_chain, ad_default→av_default, TA→TAv, goA→goAv, goR→goRAv, jA→jAv, eAdler→eAv', eAdler_eq→eAv'_eq,
    adler_safe→adler_cv_safe, TV→TVv, adler_value1→adler_cv_value1, adler_value_short→adler_cv_value_short,
    adler_value_long→adler_cv_value_long, adler_value→adler_cv_value);
  - 44 carried names keep their names: 41 block lemmas (b0 … b30 with b18body, v0 … v30, w0 … w14, x0, x16, x18, x18body, y21 …
    y29 with y24body) and **three carried by a NAME COLLISION**, not a dependency. InvV's binder `b0` is block lemma b0's name and
    the fixpoint is a word match, so InvV and the two lemmas that name it (inv_step, inv_mod) are copied unchanged. Their copies
    resolve inside `Brownfield.AV` exactly as the originals do inside `Brownfield.MC`;
  - the two entry items are REPLACED. The closed instance is `eAv' adler b len := (eAv adler len).subst 0 (.const (.cap b) : Atom₂)`
    (Γ₀ = [CAP_buf], one substitution), and `eAv'_eq`'s right-hand side is tools/splice_entry_cv.py's stdout, taken whole.
- **tools/cv_port.py, one change (committed with this pin): its prose names the cap count.** Three phrases were hard-wired for two
  caps ("closed by its two caps", "the caps in the state's two cap slots", "each substituted in turn"). A table CAPW now holds the
  one-cap and two-cap wording, and any other count is refused.
  - The two-cap text is unchanged: strlcpy's `--check` reads **4 of 4 IDENTICAL** and D6's **3 of 3 IDENTICAL**, rc 0.
  - The check reaches it: a mutant CAPW[2] ("both" for "two" in the header phrase, in memory) reads 0 of 4 and 0 of 3, +1 B per
    file, rc 1.
  - adler's outputs from the engine before and after the change differ in those phrases only: 3 hunks in GreenAdlerCv, one line in
    each of the other four.
- **tools/mk_adler_cv_reds.py** (committed with this pin) writes the two pinned reds from the generated GreenAdlerCv, never by hand.
- **The claims:**
  - `Brownfield.AV.adler_cv_safe` is row 530's `adler_safe` statement with `eAdler adler b len` read as `eAv' adler b len`;
  - `Brownfield.AV.adler_cv_value` is row 534's `adler_value`, read the same way.

## Measured before this pin (the generator, the splice and the sources' heartbeats; no build of any port file)
- **Dry run** (outputs dumped to scratch only):
  - 5 files of 276, 132, 135, 131 and 174 lines (848 in all);
  - 62 items carried (32/9/6/6/9: 61 named and one `example`, the 30-block length);
  - 10 items not carried (4/2/2/2/0: adRet bv sA PostA · PostV packV · V2's two native `adlerVal` examples · umod65521 umod_lt);
  - names opened from `Brownfield.MC` per file: PostA adRet sA · PostV packV sA · PostV packV · packV umod65521 umod_lt ·
    PostV packV umod65521;
  - every rename fired: tl_adler_mc_body 7, DlA 2, FatA 14, FatA_subst 83, ad_chain 3, ad_default 2, TA 44, goA 69, goR 3, jA 64,
    eAdler 5, eAdler_eq 4, adler_safe 1, TV 52, adler_value1 2, adler_value_short 2, adler_value_long 2, adler_value 1;
  - `#print axioms` lines: 3/2/2/2/2 (Cv gains one for `eAv'_eq`).
- **No silent shadowing** (a seat card: inside `Brownfield.AV` a `Brownfield.x` is found before an opened
  `Brownfield.MC.x`). Each of the 7 opened names is declared elsewhere only in GreenAdler … V4 (namespace `Brownfield`) or in other
  sub-namespaces (SU, SL, CR). `tools/import_closure.py` puts GreenAdler, GreenAdlerV1, TL_adler, GreenUnescV1, GreenStrlcpyV1,
  GreenCrc32, GreenStrlcpy1 and GreenUnesc1 OUT of the closure of GreenAdlerV4MC and AdlerCvProbe.
- **The generator's refusals on adler's config, red first** (mutant config copies through `build()`, nothing written):
  - M1 drops the eAdler_eq rename: rc 2, "old name eAdler_eq survives";
  - M2 drops goR's rename: rc 2, "carried goR has no rename and is not in KEEP";
  - M3 adds a second cap to the map: rc 2, "Γ₀ ['CAP_buf'] is not ['CAP_buf', 'CAP_len']";
  - M4 drops b18body from KEEP: rc 2;
  - the unmutated config: rc 0.
- **The spliced entry** equals GreenAdlerMC's `eAdler_eq` right-hand side after FOUR named normalisations (8 rewrites; strlcpy's
  port met the first three): FatA→FatAv (1), `(bv 0)` → T's w64 literal `(.const (.bits .w64 (BitVec.ofNat Width.w64.n 0)))` (4),
  `(.const (.bits .w32 0))` → T's w32 literal (1), and a letOp operand list's element parenthesised (2). The state's cap slot reads
  `(.const (.cap b))`, sA's.
- **The sources' heartbeats, per declaration** (tools/hb_profile.py: every theorem and example of the five MC files, verbatim, each
  under Mathlib's `#count_heartbeats in`, in `Brownfield.MC.HB`; tools/hb_table.py reads the log; units of 1000, the units of
  `maxHeartbeats` 200000):
  - **bf-283 (attempts/AdlerMcHb.lean) is an INSTRUMENT DEFECT, kept on record.** `#count_heartbeats in` does not set
    `Elab.async false`, and this toolchain elaborates a proof in its own task, so the 60 readings were headers only (max 321). The
    control that showed it: row 536's b18 with two trips had TIMED OUT at 200000.
  - **bf-284 (AdlerMcHb2, `Elab.async false`): elaboration AND kernel.** b23 228,952 · y24body 223,305 · x18body 219,745 ·
    b18body 214,816, then w10 27,596; total 1,204,848. Four readings exceed 200000 in files that build green, so the kernel's check
    is in the count and outside the limit.
  - **bf-285 (AdlerMcHb3, plus `debug.skipKernelTC`, a measurement only): elaboration alone, which is what the limit bounds.**
    b23 **114,780** · y24body **111,239** · x18body **109,014** · b18body **105,665**; then w10 17,377 and b0 14,960; total
    671,747. Each EXIT=0, 0 errors.
  - So **the four DO16 trip lemmas carry 66 % of the sources' elaboration** (440,698 of 671,747), each at 53–57 % of the limit,
    and every other declaration is under 9 % of it.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| AV1 | **The dispatcher keeps its shape.** `av_chain` and the `example` (30 tested blocks) close by `rfl`. So does `av_default`, against MC's own `adRet`: block 30 is a `ret` with no load, so `--cap-var` inserts nothing there. | the build; the three items carry the source's text |
| AV2 | **The closed instance folds.** `eAv'_eq` closes by `rfl` on `[propext]` at most (eSv'_eq, eCv'_eq and eUv'_eq: `[propext]`). | the build; `#print axioms` |
| AV3 | **GREEN with the SAME tactic text.** One build of target `Brownfield.GreenAdlerCvV4` builds all five files: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `adler_cv_safe`, `adler_cv_value` and every printed lemma are within `[propext, Classical.choice, Quot.sound]`. **0 library lines, 0 new stepper rules, 0 edits** to the five sources, TL_adler_mc, TL_adler_cv and the steppers. After this pin the stage only ADDS files. `letRet_rule` (vrun's in Stepper.lean:159, vrunV's in StepperV.lean:47) takes each of the 35 inserted letE. | EXIT; errors; axioms; `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files |
| AV4 | **No heartbeat timeout, and the trips grow by a predicted factor.** The cap-var term adds 16 letE to each 80-step DO16 trip. If a step's cost scales with the rest of the block, a trip's elaboration grows by about (96/80)² = 1.44×. **Pinned:** each of the four trip lemmas (b23, y24body, x18body, b18body) reads **1.1× to 1.6×** its bf-285 reading in the port's elaboration-only profile, so **all are under 200,000** (b23 at 1.6× is 183,648). Every other declaration reads under 40,000. | tools/hb_profile.py `--skip-kernel` over the five outputs (namespace AV), one audit after the green; hb_table |
| AV5 | **Budget.** ≤ 2 builds to green (≤ 5 counting the two pinned reds and the AV4 profile), each `ticket P2`, on committed sources. **0 hand edits to a generated file**: a defect is fixed in the generator, and the files are regenerated. Each port module builds within 6× its source module's time (bf-129: 15, 1.6, 2.2, 10 and 11 s). | the logs; `git log` on the five files |
| AV6 | **MA, the cap's binding is seen** (attempts/AdlerCvMutA.lean = GreenAdlerCv.lean with eAv''s definition substituting `.cap (b + 1)`; one line, audit mode): **RED, TWO errors, both on `eAv'_eq`**: the declaration-level "Not a definitional equality" and the `rfl` term's mismatch (row 585's rule: a failed `theorem … := rfl` counts two). There are 0 errors in adler_cv_safe, which elaborates against eAv'_eq's stated type. | the log's error lines |
| AV7 | **MB, the binding is load-bearing** (MA plus the spliced right-hand side's cap slot changed to `.cap (b + 1)` to agree; two lines): **eAv'_eq is green**, and there is **ONE error, inside adler_cv_safe, at the second `rfl` of `exact jAv (b0 …) rfl rfl`** (jA's `ha'`). The entry's state then carries cap `b + 1` where `sA … b` carries `b`. b0 … b30, which are generic in b, have 0 errors. | the log's error lines |

## Not in this stage
Stages 1–4 and the x86 composition (row 586's template: TYPED by TypedS, STATICS, SRC by SrcRS/SrcRN with blocks 18 and 24 cut,
X86 by G) follow, each pinned first.

## What would show this file wrong
- a library, source or stepper edit;
- an axiom beyond the three;
- a hand edit to a generated file;
- a red whose site is not the one pinned;
- strlcpy's or D6's `--check` reading anything but identical after the CAPW change;
- a trip lemma's factor outside 1.1–1.6× (the cost model is wrong, even if the build is green);
- this file edited after any of the five Lean files exists.
