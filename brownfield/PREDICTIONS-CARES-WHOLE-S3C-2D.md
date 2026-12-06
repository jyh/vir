# PREDICTIONS-CARES-WHOLE-S3C-2D — STATUS-vir row 792 S3c-2d: the question's tail and the OPT record (pinned before its build)

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why
S3c-2's last two blocks write past and into the label output, so S4 can only read the buffer if both heaps are EXACT.
- b46 stores five bytes at q, …, q + 4, where |P| = q: each store is an APPEND past P.
- b51 stores four bytes at q + 1, …, q + 4 INTO the memset's 11 zeros (opt47W hands it `P ++ List.replicate 11 0`).

Two design probes read both stops before this pin (commit 7d38674):
- bf-750, probe 10 (b46): one stepper run whose fold appends (`put_app_j`, `put_app_jI`, the list kept right-associated)
  reaches the max_udp_size test. The heap is `put call (P ++ [0, type hi, type lo, class hi, class lo]) g`.
- bf-751, probe 11 (b51): `put_set_k` sets the k-th cell of the suffix of `P ++ L` at |P| + k, and was proved at its first
  build. `Int.add_assoc` takes T's `q + 1 + 0` to `q + 1`, so the pattern `ua + (t + k)` reads t = q and k = 1. The stepper
  reaches the jump to 52 with `put call (P ++ [0, 0, 41, udp hi, udp lo, 0, 0, 0, 0, 0, 0]) g`.
- bf-748 and bf-749 were spent: a discharger's `; omega` on a continuation line sat left of the tactic sequence's first
  tactic, and the parser is column-sensitive. One line fixed it.

## The objects
- **`tools/mk_cares_whole_s1.py --s3c2d`**, a new mode. Every other mode's output is unchanged (`cmp` 0 each, measured at the
  pin on all 14 files). Everything the statements say is READ from T, and anything else is refused:
  - each block opens with the movechk guard `q + 1 = 0`, and its other arm is the one taken;
  - every store is into the heap `call`, at q + c;
  - each stored byte is a literal, or a slot's high or low byte through T's chain: `ashr 8`, `and 255`, `trunc 8`, `toIntU`;
  - b46 jumps to {47, 52}, b51 to {52}; each jump changes q alone, and q's new value is kept in T's own text (`q + 1 + 4`,
    `q + 1 + 10`);
  - b46's stores are appends at q + 0, …, q + 4, and q moves past them;
  - b51's stores are distinct cells of the K-zero suffix, where K = 11 is b51's own q increment;
  - b46's test is `not[cmp eq max_udp_size.addr 0]`: then → 47, else → 52.
  - The mode read: b46 stores `0, hi type.addr, lo type.addr, hi dnsclass.addr, lo dnsclass.addr`; b51 stores `q+1: 0, q+2: 41,
    q+3: hi max_udp_size.addr, q+4: lo max_udp_size.addr`.
- **`Brownfield/GreenCaresWholeJS3c2d.lean`** holds:
  - the tools: `tc_lo` and `tc_hi` (a 16-bit field's bytes from a 32-bit int, with the msb set or clear), `put_app_j`,
    `put_app_jI`, `put_set_k` and `put_set_kI`;
  - the folds `vfoldA` and `vfoldK`, and the runs `vrunVWSPA` and `vrunVWSPK`, which alternate S3c-2a's `vstepVWSP` with them;
  - `endW` (b46): from `put call P g` with |P| = q and q + 5 ≤ Lc, it continues to H47 (max_udp_size ≠ 0) or H52
    (max_udp_size = 0). Each continuation receives q' = q + 5 and the heap `put call (P ++ [0, b0, b1, b2, b3]) g`, its bytes
    named by their spec: `type / 256 % 256`, `type % 256`, `class / 256 % 256`, `class % 256`;
  - `optW` (b51): from opt47W's exact H51 state (`w6137 = BitVec.ofNat 64 11`, the heap `put call (P ++ List.replicate 11 0) g`)
    to H52 with q' = q + 11 and `put call (P ++ [0, 0, 41, b0, b1, 0, 0, 0, 0, 0, 0]) g`, where b0 and b1 are max_udp_size's
    bytes.
- **`Brownfield/GreenCaresWholeJS3c2dRed.lean`** holds three statement mutants. The proofs are generated from T, unchanged:
  - `endW_type`: the type stored little-endian;
  - `endW_root`: no root 0, and q + 4;
  - `optW_type`: the OPT type claimed as 42.
- The open-collision census (`tools/open_census.py --dry`) reads 0 findings over both files.

## Predictions
| id | prediction |
|---|---|
| WS3C2D-1 | Both generated files equal a fresh regeneration (`cmp` 0). The other seven modes' 14 files still do. |
| WS3C2D-2 | bf-752, `PRIO=P2 ./logged-build.sh bf-752 Brownfield.GreenCaresWholeJS3c2d`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All eight theorems print axioms within the standard three. |
| WS3C2D-3 | bf-753, `PRIO=P2 ./logged-build.sh bf-753 Brownfield.GreenCaresWholeJS3c2dRed`, ends with `saltbuild EXIT≠0` and exactly 5 errors:<br>• `endW_type`: 2, at :30 and :32 (each leaf's `exact`, the type's high-byte proof against the low-byte claim);<br>• `endW_root`: 2, at :47 and :49;<br>• `optW_type`: 1, at :59;<br>• none on any other line. |
| WS3C2D-4 | 2 object logs: green at the first build. Priced 2–4: both stops were read by probes, and the leaves are hdrW's shape. |
| WS3C2D-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |
| WS3C2D-6 | bf-752 has no heartbeat or deterministic-timeout error, although the weighted planner flags b46 and b51 under every reading (PRICE-CARES-WHOLE-LEAN, cares_whole_j: b46 439,535 PINNED / 599,593 WALKED, b51 419,109 / 579,167). Both probes stepped the whole of each block under the default limit. |
