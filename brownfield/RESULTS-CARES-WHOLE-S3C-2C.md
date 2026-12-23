# RESULTS-CARES-WHOLE-S3C-2C — STATUS-vir row 792 S3c-2c: the entry block and ENOMEM, proved and scored

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S3C-2C, pinned at
51b68c8 before any build of its objects. Two object logs: bf-745 (EXIT=0) and bf-746 (EXIT=1, the red as predicted).

## Verdict: 5 of 5 HOLD, at the first build
- `w0W` steps the whole's entry block. Its continuation receives T's initial state and both out-cells exact:
  `Function.update gB (bufp + 0) 0` (NULL, the int tag) and `Function.update gL (buflenp + 0) 0`.
  - The generator read that state component by component from T's jump tuple: 13 slots set, each a parameter or a zero.
- `w5W` steps ENOMEM: retval 15, then block 55.

| id | verdict | the measurement |
|---|---|---|
| WS3C2C-1 | **HOLDS** | Both files regenerate `cmp` 0, and so do the other six modes' twelve. |
| WS3C2C-2 | **HOLDS** | bf-745: `saltbuild EXIT=0`, 0 errors, 0 `sorry`. `w0W` and `w5W` print [propext, Classical.choice, Quot.sound]. |
| WS3C2C-3 | **HOLDS** | bf-746: `saltbuild EXIT=1`, exactly 1 error, at :21:12 (`exact jWj H1`: the claimed cell 1 against the stored 0). |
| WS3C2C-4 | **HOLDS** | 2 object logs. |
| WS3C2C-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 51b68c8^..51b68c8` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |

## What remains of S3c-2, then S4
- **b46**: the root 0, then q + 1, the type and the class (two big-endian 16-bit fields from 32-bit ints), q + 4, then the
  max_udp_size test. It has 10 stores, 3 loads, 4 gep-chain probes and 3 movechk guards.
- **b51**: the OPT record (q + 1, type 41, class = max_udp_size, q + 10). It has 8 stores, 3 loads and 4 gep-chain probes.
- Both carry stage 3's heartbeat flags. Each needs a byte lemma for a 32-bit source, whose `sshiftRight` may see a set msb:
  `qid_hi` assumed a clear one.
- Then S4, against `CWS.query`.
