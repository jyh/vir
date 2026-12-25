# PREDICTIONS — STATUS-vir row 746, strlcpy's stages 0a–0d: the HARDENED term, its SAFETY triple and its VALUE

Pinned 2026-12-05 by the 178th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. PRICE-HARDENED-NEXT item 3 prices the row (strlcpy hardened through x86, its closed witness and main side, the
list re-run: 6–10 logs). Template: row 745's D6 stage 0 (PREDICTIONS-HARDENED-UJ-0, 8/8). The red's site is fixed in a dated
addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
- **T control.** At the recorded command (`--layer --no-default --movechk --cap-var`, PREDICTIONS-STRLCPY-CV0), T reprints
  Brownfield/TL_strlcpy_mcv.lean byte for byte (`cmp` rc 0).
- **The hardened print** (`--poison-join --movechk-formed` added): T ACCEPTED, 16 blocks (15 tested and the default), `arrays=[]`
  (no frame array, so no poison fill: the miss row 743 paid for cannot occur here). Counted in each file: `.store` 5 → 5, `.load`
  8 → 12, `.letE` 13 → 21, `.letOp` 39 → 43, `FAULT` 0 → 0. The print names no local path (0 home or tmp paths, by the pre-commit hook's own needles).
- **The token diff of the two dispatcher bodies** (a seat card; scratch body_tokdiff.py, difflib over `( ) [ ] ,`
  tokens): 8,069 → 8,525 tokens (+456 = 4 × 113 + 4), 134 hunks: **4 inserts of 113 tokens, each one poison statement** (a `.letE`
  whose `.ite` tests `0 ≤ v ∧ v ≤ 255` and whose else arm loads at −1), 4 inserts of one `)` (each statement's close), and 126
  single-token replaces, every one a de Bruijn shift `.var n` → `.var (n + 1)` under the new binder. Nothing else moves.
- **The poison census** (tools/poison_census.py): block 3 (7 loads, **2 statements**) and block 12 (5 loads, **2 statements**);
  every other block and the default read nothing. **4 statements, 12 loads**, as the price measured.
- **The two-arm blocks** (scratch block_print.py): each of blocks 3 and 12 opens on src's movechk test `o + 1 = 0` and holds ONE
  read in EACH arm, both at src's offset o (the state's `o1`); the else arm's extra load is the movechk probe at `(o + 1) − 1`,
  which takes no statement. In the plain proofs `vrunV` decides that test from `0 ≤ o` with no tactic step (block 3 in s2/s2V,
  block 12 in y12/y12V go straight to the byte test's `ite_cases`), so at L2 each declaration steps ONE of its block's two
  statements. Stage 3 (`vrunRSN`, no such context) is where both arms are walked: the named risk of the stage-3 pin, measured
  there before it is pinned (a seat card; SrcUj's y12R needed 214,199 heartbeats).
- **The dry derivation** (tools/mk_strlcpy_cvj.py into scratch, committed with this pin): every rename prints the tokens it touches
  and no plain name survives (asserted); every edit anchor at its stated count; 1 byte fact per reading lemma (4 in all).
  tools/open_census.py over the five dry files, the dry dir holding only them: **0 findings** (5,182 declarations indexed). The
  new tokens `Brownfield.SVJ`, `FatSvj`, `TSvj`, `eSvj`, `DlSvj`, `goSvj`, `jSvj`, `goRSvj`, `svj_chain`, `svj_default`,
  `strlcpy_cvj_safe`, `strlcpy_cvj_value`, `GreenStrlcpyCvJ`, `StrlcpyCvjProbe`, `tl_strlcpy_mcvj`, `wf_svj`, `fn_svj` each occur 0
  times in the tree (`git grep -w -F`, .lean and .py; control `FatSv` 55). `Brownfield.SJ` is taken (StepJ's namespace), so the
  family's namespace is `Brownfield.SVJ`.

## The price, re-measured (no figure below is a prediction)
The plain chain, from the tree: 4 L2 files (GreenStrlcpyCv1 130 lines, Cv2 93, CvV1 105, CvV2 104) + S2B TypedSv 69, StaticsSv 63,
EnvSv 30, TransferSv 55, SrcSv 187, SrcTypedSv 21, InstSv 39, X86Sv 87 (`sv_noFaultP`, `strlcpy_x86`). By row 745's measured
costs per stage (stage 0: 2 logs; stages 1–3: 2–5; stage 4a: 2–3; the witness, main side and list: 2–3): **8–13 logs**, against
the price's 6–10; the top of that range is stage 3's two-arm risk. Order: stage 0 → stages 1–3 → stage 4a → the witness, main side
and the hardened list regenerated. Not planned: a twin of `strlcpy_x86_of_gen` (the hardened list's rows carry none).

## The objects (this pin)
- **0a** `Brownfield/TL_strlcpy_mcvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-STRLCPY/strlcpy.O0.ll --layer
  --no-default --movechk --cap-var --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_strlcpy_mcvj`;
  `Brownfield/StrlcpyCvjProbe.lean` by tools/mk_strlcpy_cvj.py.
- **0b** `Brownfield/GreenStrlcpyCvJ1.lean` and `GreenStrlcpyCvJ2.lean` by the same tool: GreenStrlcpyCv1/Cv2 under asserted renames
  (`Brownfield.SV` → `Brownfield.SVJ`, `Sv` → `Svj`, `_sv` → `_svj`, `sv_` → `svj_`, `mcv` → `mcvj`, the probe's and Cv1's
  modules, `strlcpy_cv_` → `strlcpy_cvj_`), `vrunVJ` for `vrunV` (12 + 11), `import Brownfield.S2B.StepJ`, `hbyte` (∀ j, 0 ≤ j →
  j < Ls → fs (s + j) a byte) on s2, s0, strlcpy_of_b8, y12, y8 and the claim (passed at all 6 calls), and 2 byte facts at
  `s + o`: s2 (block 3) and y12 (block 12), each after the lemma's `hoLs`.
- **0c** `Brownfield/GreenStrlcpyCvJV1.lean`: GreenStrlcpyCvV1 the same way; `hbyte` on s2V, s0V and strlcpy_v1 (2 calls); 1 fact at
  `s + o` in s2V (block 3).
- **0d** `Brownfield/GreenStrlcpyCvJV2.lean`: GreenStrlcpyCvV2 the same way; `hbyte` on y12V, y8V and the claim (4 calls); 1 fact at
  `s + o` in y12V (block 12).

## Predictions
| id | prediction |
|---|---|
| HL1 | The committed TL file is the scratch print byte for byte (so: 4 statements, 12 loads, 5 stores, 0 `FAULT`). |
| HL2 | StrlcpyCvjProbe GREEN at its first build: `wf_svj` (`wfB 2`), `fn_svj`, `ok2_svj` and the control `wf_svj_short` (`wfB 1` false), each by `decide +kernel`, within the three axioms. |
| HL3 | GreenStrlcpyCvJ1 and GreenStrlcpyCvJ2 GREEN at their first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `strlcpy_cvj_safe` has exactly the plain claim's hypotheses plus `hbyte`, the same conclusion, on the three axioms; `vrunVJ` steps every statement it meets (no hand step). |
| HL4 | GreenStrlcpyCvJV1 GREEN at the same build; `s2V`, `strlcpy_v1` within the three axioms. |
| HL5 | GreenStrlcpyCvJV2 GREEN at the same build: `strlcpy_cvj_value` = the plain value claim's hypotheses plus `hbyte`, the same conclusion, on the three axioms. ONE build (`Brownfield.GreenStrlcpyCvJV2`, which imports the other four) is the first build of all five files. |
| HL6 | At that first build `vrunVJ` decides src's `o + 1 = 0` test from `0 ≤ o` as `vrunV` did, so no `ite_cases` is added and the hardened tactic text is the plain's plus the renames, `hbyte` and the 4 facts; any error is a heartbeat limit (none of these declarations steps more than one statement). |
| HL7 | **The red** (attempts/GreenStrlcpyCvJ1MutB.lean, audit): the green GreenStrlcpyCvJ1 with s2's fact `hbo` deleted: **exactly ONE error, in s2, at block 3** (`vrunVJ` stops at the statement it cannot close; the next tactic, the byte test's `ite_cases`, meets it); the site in the addendum. |
| HL8 | Budget ≤ 4 logs at P2 for this pin (the green build, the red, two spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it (then a fact moves or becomes a lemma argument); a hand step
needed for a poison statement; an `ite_cases` needed for src's movechk test; an axiom beyond the three; this file edited after the
objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 16:30 PST, before the red is built)
- **bf-612** (`saltbuild EXIT=0`, 18 s by the log's start/end stamps, P2): 0 errors in both orders, 0 `sorry`, no warning in any
  of the six new files; all six modules built (TL_strlcpy_mcvj 1.6 s, StrlcpyCvjProbe 1.1 s, GreenStrlcpyCvJ1 2.9 s, CvJ2 1.9 s,
  CvJV1 2.9 s, CvJV2 1.9 s); the probe's four checks and `eSvj'_eq` each on [propext]; `s2`, `strlcpy_of_b8`, `y12`, `y8`,
  `strlcpy_cvj_safe`, `s2V`, `strlcpy_v1`, `y12V`, `y8V`, `strlcpy_cvj_value` on [propext, Classical.choice, Quot.sound]. GREEN at
  the first build. The objects are byte-equal to the dry run (`cmp`, five files) and the TL file to the scratch print (HL1).
- **The red** attempts/GreenStrlcpyCvJ1MutB.lean: the green GreenStrlcpyCvJ1 with s2's `have hbo …` deleted by `awk` (one line;
  `diff`: line 75 of the green only; V1's `hbo` is in another file and untouched). **HL7's site: :77:25**, the second `rfl` of the
  `ite_cases` after `refine goSvj 3 …; vrunVJ` (row 745's rule, held there four times), derived by codepoint column from the red
  file (line 77, columns 21 and 25 for the two `rfl`). No prediction moves.
