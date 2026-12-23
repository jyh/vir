# PRICE-CARES-WHOLE-0B — stage 0b for the whole of c-ares `ares_create_query`: the value triple of the hardened term against `Brownfield.CWS.query` (STATUS-vir row 792)

Written 2026-12-06 by the 185th vir head on local branch `brownfield-layer`, after stage 0a (RESULTS-CARES-WHOLE-0A: the 323,692-byte
hardened term elaborates and passes the source-side tests at the first build, 61.5 s). **No Lean; nothing here is a prediction.**
Every log figure is an ESTIMATE. The block correspondence is measured.

## 1. Measured: where the existing proofs land (a scratch script over T's labels, rerunnable from cut_planner.EXTRA)
- **The 1.11.0 and 1.12.0 writers have identical T labels.** The 1.12.0 writer (`cares_encode_fixed`, `len` 64-bit as here) is
  the template.
- **The label loop.** Writer b4–b29 (`while.cond` … `if.end59`) is whole b19–b44, the same labels in the same order once trailing
  digits are stripped, at tag offset +15. Its inner loops (writer b8, b19) are whole b23 and b34; the outer loop (writer b4) is
  whole b19.
- **The "." test.** Writer b0–b3 corresponds by shape to whole b15–b18 (`if.end43`, `land.lhs.true`, `if.then52`, `if.end53`).
- **New code, 26 blocks:**
  - b0–b14: entry; the strlen loop b1–b3 (W4); the malloc and its NULL test b4–b5; the header memset loop b6–b9 (W6); the header
    stores b10–b14 (QID, opcode, the RD branch, QDCOUNT, ARCOUNT);
  - b45–b55: the root label and the question b45–b46; the OPT memset loop and record b47–b51; the 255-byte check b52–b53; the
    out-parameters and return b54–b55.
- **The template's proofs, both of the 1.12.0 writer:** GreenCaresSafe (306 lines: the state, the chain, safety) and, on it,
  GreenCaresV1/V2 (602 lines: the value). They contain:
  - the inner loops `c8V` and `c19V`;
  - the outer loop `o4V`;
  - per-exit lemmas `v32`, `v6`, `v17`, `v31`, `v30`, `v28`, `v16`;
  - the entry `v0V`.
  - All are stated over the writer's state `sC n rv ln t m p q0 name b15 b31` and `TCV`'s triple (`RegionAt name ∗ RegionAt q0`
    → `PostV`). The whole function's state carries every slot of its 56-block layout.

## 2. The steps, in order (ESTIMATES in logs)
| step | what | logs |
|---|---|---|
| S1 | the whole's state `sW` (its slots read from T's layout, never typed), its pre-condition (`RegionAt name`, the heap region `CAP_call` of exactly the C's size, the `bufp` and `buflenp` cells) and its post-condition (the return code, the heap bytes and the two cells against `query`), with a probe file that elaborates them | 1–3 |
| S2a | **no Lean:** the mapped blocks' bodies compared token by token (writer b0–b29 against whole b15–b44 under a slot map derived from both layouts; a seat card: one line can hide a whole fill). A block that differs beyond the map is priced on its own | 0 |
| S2 | the label loop and the "." test by a GENERATOR from the 1.12.0 writer's value files: tags +15, the state tuple mapped, the slots the loop does not touch carried as a fixed frame (the A1/B1 method of rows 765–771, with a slot map instead of one changed block) | 2–6 |
| S3 | the new blocks: the strlen loop (a port of cares_size's value proof, its own strlen loop), the two memset loops (fixed counts 12 and 11: new invariants), and the straight-line blocks by per-block `vrunV` lemmas. b46 and b51 may need cuts here too: they carry stage 3's flags and the most stores | 4–12 |
| S4 | the claim: the blocks assembled into `whole_value`, the ret code and bytes against `query`, including the 255-byte check's arithmetic (buflen = 12 + \|enc\| + 4, + 11) | 1–4 |
| **0b** | | **8–25** |

That is the same band as PRICE-CARES-WHOLE-LEAN §3 gave 0b before 0a. 0a moved nothing: it measured that size is no wall for
elaboration or the source-side checks, and 0b's risk was never there.

## 3. The recommendation
**S1, then S2a (no Lean), then S2.**
- S2 is the lever: if the port by generator works, 30 of the 56 blocks come from proofs that already exist.
- If S2a finds the bodies differ beyond a slot map, S2 is repriced before any generator is written.
- Each step gets its own predictions file before its first build (the row 722 form).

## What would show this price wrong
- S2a finding a mapped block whose body differs beyond renaming: the writer was cut from this function, but the extraction
  edited it (D1–D6, extract_cares.py). Those deviations are exactly where it would differ.
- The writer's tactic text naming tuple positions that move under the slot map (a `show` or a `simp` list over `.fst`/`.snd`
  chains). The generator then needs per-lemma edits, and S2 moves toward its top.
- b46 or b51 over the heartbeat budget at 0b as well as at stage 3. Then S3 gains cuts that are not priced here.

## ADDENDUM 1 (the same head): S2a DONE, taken before S1 (it needs no Lean and could reprice S2)
`tools/cares_whole_s2a.py` (logs/cares-whole-s2a.out) compares the 1.12.0 writer's b0–b29 with the whole's b15–b44, arm by arm,
under a slot map derived from T's info:
- the map: same-named slots; the writer's buffer cap `q0` to the whole's heap cap `call`; the two numbered booleans in order;
- every other whole slot (15 of them: dnsclass, type, id, rd, max_udp_size, their .addr slots, buflen, w6, w6137, bufp,
  buflenp) is a FRAME, which a mapped block must pass through unchanged;
- each block's binders are renamed in first-appearance order;
- joined `letE`s are compared whole.
`--selftest` T1–T4: a block equals itself; a pair one block off DIFFERS; the map sends `q0` to the heap cap; and the binder
renaming does work (b4/b19 EQUAL with it, DIFF without).

**26 of 30 mapped blocks are EQUAL up to the slot map: the whole label loop and its exits but two.** The 4 DIFFs are each a named
difference between the writer as cut and the whole function, none in the loop body:
- b0/b15: the writer's ENTRY initialises len, p, q and name.addr and reads offset 0, where the whole reaches the "." test
  mid-function;
- b3/b18: the whole's `q += HFIXEDSZ` (:175) and its probe; the writer starts at the name;
- b6/b21 and b17/b32: the two bad-name exits. The writer returns −1 (extract_cares.py's D3) where the whole sets `retval` to 8,
  ARES_EBADNAME, and jumps to its own return.

**For S2:** the frame passes through every mapped loop block, so the port's slot map is exactly the one measured here. The four
DIFF blocks are written by hand, as S3's straight-line blocks are. S2 stays at 2–6 logs, now with evidence for its low end. The
second risk stands (tactic text naming tuple positions), since this compares terms, not proofs.

## ADDENDUM 2 (the same head): S1's design facts, measured, for the head that writes it
- **The template to follow:** GreenCaresFixedCvJ (the hardened cap-var writer) lines 1–60, which is GreenCaresSafe's skeleton
  re-targeted. Its pieces: `Dl`/`Fat`; the chain theorem and its block count by `rfl`; the default by `rfl`; `Fat_subst`; the
  state; the triple `T…`; `go…`/`goR…`/`j…`; the return lemma, stepped by `vrunVJ`.
- **Chain and default.** The whole has 55 tested blocks and a default (56 labels, `--no-default`), so its chain is
  `splitN 110` (the writer's 32 is `splitN 64`). The default, spliced by `tools/splice_default.py
  Brownfield/TL_cares_whole_mcvj.lean tl_cares_whole_mcvj_body 54`, is `(.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.var
  0)))))))))`: `ret retval`, slot 6 in T's layout. That is the writer's `dRetC` shape, five slots deeper.
- **The state** has 24 slots after the tag (T's layout, cares_whole_s2a.py's MAP line). Generate it from `info['layout']` by
  each slot's LLVM type (i32 `bits 32`, i64 `bits 64`, a pointer's offset Int, a cap, i1 Bool), as `sC` was written for the
  writer's 9. Never type it.
- **FOUR regions** (name, the heap `call`, the cells `bufp` and `buflenp`), where every brownfield chain so far has at most
  two. A `git grep` over Brownfield/ for three `RegionAt … ∗` in one pre-condition finds none.
  - VIRL2's `∗` is `infixr:35` (l2/VIRL2/Logic.lean:47), so `A ∗ B ∗ C ∗ D` is `A ∗ (B ∗ (C ∗ D))`.
  - `post_ex` (GreenStrlcpy2) turns ONE trailing region existential. For three, the return lemma needs a `post_ex3`, from
    `sep_mono` and `sep_assoc` (l2/VIRL2/OwnAll.lean:14–26). That is the one new lemma S1 owes.
    **SUPERSEDED (ADDENDUM 3):** S1 owes no `post_ex3`, because the value post is exact. It owed four STEPPER rules instead.
- **The heap's size in the pre-condition** is the C's: strlen + 2 + 12 + 4, + 11 when max_udp_size ≠ 0 (route H's contract,
  cares_whole_interp.py's `size`). It is stated over the name's zero at z, as the writer states its room `z + 2`.

## ADDENDUM 3 (186th head): S1 DONE (RESULTS-CARES-WHOLE-S1: 4 HOLD, 3 FALSE (WS1-2 as pinned, WS1-6, WS1-7 as worded), green at bf-701), and two corrections to ADDENDUM 2
- **No `post_ex3`.** The template's VALUE files (GreenCaresV1/V2/VT) name 0 of GreenCaresSafe's safety lemmas, so the whole's
  per-block triple `TWV` follows `TFjV`: an EXACT post over four regions, its return lemma closed by `⟨rfl, h⟩`. S4 weakens the
  exact post to `query`'s form.
- **Four regions needed stepper RULES, not a lemma.** `ldR`/`stR` match only a top-level two-region `∗`. Brownfield/S2B/StepW.lean
  adds `ldM`, `stM`, `st3` and `st4`, and `vrunVW`. Each rule is needed: one mutant each is red beside a green twin (bf-702).
- **For S2:** regions in the order name, call, bufp, buflenp. A heap byte fact in the form
  `0 ≤ gC (call + (s_q + k)) ∧ gC (call + (s_q + k)) ≤ 255` closes a poison join under `vrunVW` (w11).
- **The price.** S1 took 3 logs against its 1–3. 0b stands at 8–25.

## ADDENDUM 4 (186th head): S2 DONE in 6 logs (the top of its 2–6); what S3 inherits
- **S2-1 and S2-2.** RESULTS-CARES-WHOLE-S2-1 and RESULTS-CARES-WHOLE-S2-2 report the whole's label loop as proved, b19–b45.
  The four theorems are `o19W`, `v31W`, `c23W` and `c34W`. They are ported from the hardened writer by tools/mk_cares_whole_s2.py
  with its tactic text, under counted edits:
  - the abstract post `v0 oC oB oL`;
  - the continuations Hfail (b55, retval 8) and Hok (b46);
  - K = 12 for the header;
  - one premise the writer derived and the whole must state, `0 ≤ m`.
- **What the census said.** It split S2 before any build: the inner loops ported by renames, the outer loop by restatement. Its
  "tuple positions in tactic text" risk measured 0.
- **What the logs found.** Two of S2's six logs were defects the predictions had not foreseen: a name capture (bf-703) and the
  `0 ≤ m` premise (bf-706). Each was fixed in the generator, never by hand.
- **S3, re-scoped.** The blocks no proof covers yet:
  - b0 (the cells := 0);
  - the strlen loop b1–b3;
  - b4–b5 (the heap cap and its NULL test);
  - the header memset loop b6–b9 and its stores b10–b14;
  - b15–b18 (the "." test and `q += 12`: the writer's v0V analog, now with the header as P's first 12 bytes);
  - b46 (the root 0 and the question);
  - the OPT memset loop and record b47–b51;
  - the 255-byte check b52–b53.
  w53, w54 and w55 exist from S1. The price stays 4–12 logs. b46 and b51 carry stage 3's flags.
