# PREDICTIONS-TRIPLEH-H3 — STATUS-vir row 862 H3: `dn_total` and the hang's pair at D3 on one semantics (pinned before the builds)

Written 2026-12-07 by the 224th vir head on local branch `brownfield-layer`, after H2 (RESULTS-TRIPLEH-H2, 8 of 8 HOLD).
**Pinned BEFORE bf-1004, bf-1005, bf-1006 and bf-1007.** No build of `Brownfield.DnTotal` or of the three attempts files has run.

## Why
PRICE-MUSL-ITEM5 (b), H3: "`dn_total`: DnClaim with `TripleH` (every run under B1, SpaceOK, MsgLen returns `dnSpec`'s value);
and at D3, v1.1.2 RETURNS on ⟶₂ beside DNH's `v1_diverges_D3` (the hang's pair on one semantics)", priced 20–60 lines, 1–2
builds. H2 proved `Brownfield.DNV.Tot.dn_claim : DnClaimH`. H3 writes the statement out and takes its two D3 consequences, with no
new proof of the claim. P5e's HANG clause cites this pair.

## The objects
- **`Brownfield/DnTotal.lean`** (new; 83 lines by wc: 46 code, 22 comment and docstring, 8 blank, 5 `#print axioms`, 2
  `set_option … in`; blob 1fb377d2b188). It imports `Brownfield.GreenDnJH4` and `Brownfield.S2B.StoreUnion` (for
  `STU.union_empty` and `STU.disj_empty`, the empty frame). It declares five theorems in `Brownfield.DNV.Tot`, the H2 twin
  namespace, so `preD3`, `B1`, `PostDn` and the rest resolve as in GreenDnJ:
  - `dn_total`: DnClaimH's body written out, by `dn_claim` (a def unfolds to its body);
  - `dn_total_D3`: dn_total at D3's store. Its hypotheses come from `Brownfield.DNV.preD3` (DNH's store `wst2 msgD3 destD3 bBD3
    bDD3`: base holds `C0 00`, a compression pointer to itself; dest has 10 cells). This is the form of H2's `dn_witness_D1H`;
  - `specD3`: `(dnSpec (msgOf …) endD3 srcD3 spaceD3).1 = -1`, by `decide +kernel` (postD3's options). It is the value native
    v1.1.2 returns at D3 (DNH's DH4 docstring: native RET −1). GreenDnJ's runD3 and postD3, with DNH's v2D3_r, already imply it;
  - `v2_returns_D3_total`: from DNH's store, the ⟶₂ run of v1.1.2's term reaches `ret a` with `a.eval = some (.const (.bits .w32
    (BitVec.ofInt 32 (-1))))`. The halting clause gives the `ret` and the triple's post gives the value. No run of the term is
    computed. DNH's `v2_returns_D3` reaches the same `ret` by a 4000-step kernel run of the IR;
  - `hang_pair_D3`: v1.1.1's run never stops (`Brownfield.DNH.v1_diverges_D3.2.2`: every reached configuration has a step), and
    v1.1.2's run from the SAME configuration is not of that form (`TH.halts_not_diverges` on `dn_total_D3`). Both conjuncts are
    stated over L2's `Steps₂`/`Step₂`, from the same store.
  I read `v1_diverges_D3`'s statement (DivergeDnExpand.lean:70) before writing the pair. Its third conjunct is the form the pair
  states, over the same constants (`DNR.eD`, `DNJ.e_v1`, `DNR.wst2`, `DNW.*D3`).
- **`tools/mk_dn_total_reds.py`** (new, 91 lines, blob e8be6c2f60ee) and its three attempts files. Each is DnTotal.lean with
  exactly ONE line changed (the tool refuses otherwise) and is opened 'x'. Each red is ONE per new shape, and each fails on a
  SMALL comparison. Swapping `e_v1` for `e_v2` in a statement would make Lean unify the two lifted terms (bf-680 measured a whnf
  timeout on that shape), so no red does that:
  - **plain** `attempts/DnTotalRedPlain.lean` (blob 9a9b8b981adc): line 28, dn_total's proof `dn_claim` →
    `Brownfield.DNV.dn_claim` (the PLAIN partial claim `DnClaim`). `Triple` has no halting clause, so the term cannot have the
    statement's type. This shows the total statement stands on H2's regenerated proof. Predicted site **28:2**;
  - **value** `attempts/DnTotalRedValue.lean` (blob e5e1aec5174a): line 53, the returned i32 stated as `BitVec.ofInt 32 0`.
    This is FALSE (the post gives the spec's −1). The final `rw [hv, hv1, specD3]` leaves `some (… −1) = some (… 0)`, which the
    rewrite's `rfl` cannot close. Predicted site **53:65** (the statement's `by`: "unsolved goals" is reported there);
  - **hang** `attempts/DnTotalRedHang.lean` (blob 5f6c60cefdec): line 70, the second conjunct loses its `¬`, so it reads
    "v1.1.2 also never stops at D3". This is FALSE. `halts_not_diverges` gives the negation, and `rwa`'s `assumption` cannot use
    it. Predicted site **75:2** (the `rwa` token: the macro's `assumption` carries its position).
  No red changes a statement that another declaration in the file applies. `v2_returns_D3_total` and `hang_pair_D3` have no
  dependents, and the plain red changes a proof, not a statement. So each red's population is one declaration.
- **`tools/open_census.py`**: **0 findings** on DnTotal.lean (5 declarations, 2 named opens). On all four files there are 15
  REDECLARED, all in the three audit copies (each repeats DnTotal's 5). No module imports an audit copy, and no audit copy
  imports DnTotal, so no build sees both. This holds by construction, as in H2.

## Predictions
| id | prediction |
|---|---|
| H3-1 | bf-1004, `PRIO=P1 ./logged-build.sh bf-1004 Brownfield.DnTotal`: `saltbuild EXIT=0`; 0 errors in both orders (and plain `grep -c error` 0); 0 `declaration uses 'sorry'`; 0 lines naming `(deterministic) timeout` or `maxHeartbeats`; a `Built Brownfield.DnTotal` line. |
| H3-2 | bf-1004 carries exactly **5** axiom lines naming `'Brownfield.DNV.Tot.` (dn_total, dn_total_D3, specD3, v2_returns_D3_total, hang_pair_D3). None names `sorryAx`, and each reads "does not depend on any axioms" or a subset of `[propext, Classical.choice, Quot.sound]`. |
| H3-3 | `specD3` holds as written: S1a's spec returns **−1** at D3 (it is inside H3-1, and named so that a red there is read as a finding about the spec at D3, not about the triple). |
| H3-4 | Cost against the price (H3: 20–60 lines, 1–2 builds): green at bf-1004, the first build of record (one repair allowed and reported, so at most 2). Lines: 46 code lines, inside the price; the file is 83 by wc, 23 over the price's upper bound if comments and docstrings are counted. All lines are hand lines (no generator writes DnTotal.lean). The three audits are controls and are not counted. |
| H3-5 | Only after bf-1004 reads EXIT=0, bf-1005 `attempts/DnTotalRedPlain.lean` (audit, P1): `saltbuild EXIT=1` (no abort); exactly ONE error by the union of both orders, at **28:2**, its message containing `type mismatch`; 0 timeout lines. |
| H3-6 | Only after bf-1004 reads EXIT=0, bf-1006 `attempts/DnTotalRedValue.lean` (audit, P1): `saltbuild EXIT=1` (no abort); exactly ONE error by the union of both orders, at **53:65**, its message containing `unsolved goals`; 0 timeout lines. |
| H3-7 | Only after bf-1004 reads EXIT=0, bf-1007 `attempts/DnTotalRedHang.lean` (audit, P1): `saltbuild EXIT=1` (no abort); exactly ONE error by the union of both orders, at **75:2**, its message containing `assumption`; 0 timeout lines. |
| H3-8 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists NO file: H3 edits no existing file. It adds the module, the tool, the three attempts files, this page, RESULTS and the logs. |

## What would show it wrong
- **H3-1 red at `dn_total`:** the written statement is not DnClaimH's body. That is a transcription finding, and the statement as
  written is the one H3 claims. Diff it against GreenDnJH.lean:16 token by token before changing either.
- **H3-1 red at `v2_returns_D3_total`'s last `rw`:** the post's value term after `obtain` is not syntactically `specD3`'s left side
  (an instance or projection form). The repair is a named one-line change (`simp only [specD3]`), reported against H3-4.
- **H3-1 red at `hang_pair_D3`'s `rwa`:** the rewrite under the `∀ S` binder failed (motive). The repair is
  `simpa only [STU.union_empty] using h`, reported likewise.
- **H3-3 red:** the spec and native disagree at D3. That is a finding against S1a, not against H3. GreenDnJ's postD3 and runD3
  would then also need reading.
- **H3-5..7 at another position with the predicted message:** a position-only miss, of the kind H1-4 recorded. The red still
  shows its shape.
- **A timeout line in any red:** the failure reached a large comparison, against this page's reason for choosing these reds.

## Order
bf-1004 first. bf-1005, bf-1006 and bf-1007 run only after bf-1004 reads EXIT=0, each in the foreground at P1. Then the RESULTS page
and STATUS row 862 (H3), then row 860 (part 5, (a) against the twin: P5a first).
