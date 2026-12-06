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
