# RESULTS-MUSL-ITEM5-P5E — STATUS-vir row 860, P5e: each part of P5d's domain is necessary, scored

Scored 2026-12-07 by the 229th vir head on local branch `brownfield-layer`, against PREDICTIONS-MUSL-ITEM5-P5E pinned at
**2fd911eb** before any build. **6 of 8 HOLD, 1 PART, 1 FALSE** (both misses in the red file's count, none in the claim).

Two logs, both P1, on an idle queue (start/end from each log's own epoch stamps, read by `date -r`):

| log | target | `saltbuild EXIT` | sha256/16 | lines | ran |
|---|---|---|---|---|---|
| bf-1019 | `Brownfield.DnItem5Nec` | 0 | a7d5532fac08e671 | 1589 | 04:30:54–04:31:15 PST |
| bf-1020 | audit `attempts/DnItem5NecRed.lean` | 1 | 60b58d052d61abb0 | 1618 | 04:31:40–04:31:42 PST |

## The result
**`Brownfield.DNV.Item5N.dn_item5_nec : DnItem5Nec` is PROVED** (Brownfield/DnItem5Nec.lean, green at its first build,
[propext, Classical.choice, Quot.sound]). With P5d's `dn_item5` it completes row 860: musl's packet part 5 at L2 is TOTAL on
its domain, and no part of that domain can be dropped. At four closed witnesses that meet every hypothesis of `DnItem5` but
the domain (each store meets the precondition and is well formed), `DnItem5`'s conclusion is FALSE and v1.1.2's half holds:
- **OVERFLOW (D1, census T1):** END holds; COPY fails even at room = space; v1.1.1 has no total triple for ANY post.
- **CLAMP (D5, census T4, a 256-byte message):** END holds and COPY holds at room = space at the domain's own fuel, so D5 is
  IN the domain were its room space rather than min(space, 254); v1.1.1 RETURNS 256 there; the spec's value is −1.
- **BOUND (D6, census T11):** COPY holds; END fails, yet v1.1.1 ENDS at fuel end and RETURNS 2; the spec's value is −1.
- **HANG (D3, census T2):** COPY holds; END fails; v1.1.1's ⟶₂ run never stops, so it has no total triple for ANY post.
The value refutations need no determinism: `two_posts` reads both posts at the ONE `ret` the total triple's halting clause
gives. The kernel decided every fact at D5 on the 256-byte message after one decided equation; the whole module built in 16 s.

## Scores
| id | verdict | evidence |
|---|---|---|
| P5E-1 | HOLD | bf-1019 `saltbuild EXIT=0`; 0 errors in both orders (`:L:C: error` 0, `^error: …:L:C:` 0) and plain `grep -c error` 0; 0 `sorry`; `[882/882] Built Brownfield.DnItem5Nec (16s)` and `[881/882] Built Brownfield.DnExpandWitP5E (344ms)`; 0 home paths. Green at its first build. |
| P5E-2 | HOLD | 11 axiom lines from `Brownfield/DnItem5Nec.lean:`, each `depends on axioms: [propext, Classical.choice, Quot.sound]` (all eleven the full set); 0 `sorryAx`. |
| P5E-3 | HOLD (vacuous) | P5E-1 held, so there was no failure to place. |
| P5E-4 | **FALSE** | bf-1020 `saltbuild EXIT=1`, no abort (0 `Stack overflow`/`Aborting`/`memory_exception`), but **5** errors, not 4 (union of both orders 5 + 0; plain `grep -c error` 5): 18:44 `Application type mismatch` (N1, as pinned); **19:9 `Tactic rcases failed: hq1 : ?m.17 v σ1 is not an inductive datatype` (N1's second, unpredicted)**; 39:23 `Tactic decide proved that the proposition … is false` (N2, as pinned); 43:24 and 47:17 `Application type mismatch` (N3, N4, as pinned). Every pinned line red, with its pinned message class. |
| P5E-5 | PART | HOLD for N2: `msgD2_eq`, `r2_val` (= 3) and `specD2` (= 3) are green, so the mirror's D2 values hold in Lean. FALSE for N1: its next line (19, `obtain ⟨e1, -⟩ := hq1`) is red, see the finding. N3's and N4's other text is one line each. |
| P5E-6 | HOLD | `two_posts`'s block names no `det`/`hdet`/`step₂_det` (0); the file names `hang_pair_D3` 0 times; `not_v1_D3` names `DNH.v1_diverges_D3` and `halts_not_diverges` (2 lines); the four `OffAt` flag pairs read D1 (true, false), D5 (true, false), D6 (false, true), D3 (false, true), the table's. |
| P5E-7 | HOLD | 2 logs, within the price's 1–2. The line counts were measured at the pin and are not scored: 316 by wc (theorem blocks 124, def/abbrev blocks 45), over the price's 40–100: the PRICE MISS the pin recorded (two new stores, the count/compare split, the OffAt scaffolding). |
| P5E-8 | HOLD | `git diff --name-only --diff-filter=MDR 2fd911eb^..HEAD` lists exactly `brownfield/tools/mk_dn_wit.py`; its three modes regenerate DnExpandWit.lean, DnExpandWitH.lean and DnExpandWitP5E.lean, cmp 0 each (re-run at scoring); `mk_dn_item5_nec.py --red-check` `red cmp 0`; `open_census.py` 0 findings over the three Lean files; `dn_item5_nec.py` rc 0, `--mutant swap` rc 1. |

## FINDING (the one miss): an error-recovered application leaves the implicits ONLY its failed argument fixed UNASSIGNED
N1 made `h1` a partial `Triple` where `two_posts` takes a `TripleH`. Lean logged the mismatch (line 18) and recovered, but
`two_posts`'s implicit `Q1` is determined ONLY by `h1`'s type, so it stayed a metavariable, and the destructured `hq1` had type
`?m.17 v σ1`; the next `obtain` on it failed (line 19). A seat card covers a TYPED `have`, whose
stated type is supplied after a failure; an untyped application supplies only what its other arguments fix. **Rule for a
red pin:** a mutant on an argument that is the sole source of an implicit used later predicts a second error at the first use
that needs the implicit's shape, or the proof types that result (`obtain ⟨…⟩ : ∃ v σ1 σ2, Q1 v σ1 ∧ … := …`). The claim is
untouched: N1 is red where the necessity proof needs totality, as designed.

## What row 860 now holds (P5a–P5e)
P5a `walk1`/the domain in Lean (generated, checked against native v1); P5b `dnSpec1_dom` (the two specs agree on the domain);
P5c `dn1_claim` (v1.1.1's value, TOTAL, on its own hypotheses); P5d `dn_item5` (both versions, the same total triple, on the
domain); P5e `dn_item5_nec` (every part of the domain necessary, by four witnesses). Total logs: P5a 3, P5b 2, P5c 4, P5d 2,
P5e 2 = 13, within the price's 11–21 for (a).

## LIMITS
- L2 only; B1 assumed; MsgLen in v1.1.1's precondition (P5d's form).
- One witness per class. Necessity says each part of the domain cannot be dropped or weakened in the named way; it does not
  say the domain is the weakest set on which the two versions agree.
- N1's second error is a property of the red file's text, not of the claim; the claim's file has no red in it.
