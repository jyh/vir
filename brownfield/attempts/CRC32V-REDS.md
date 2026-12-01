# STATUS-vir row 556: CV8's reds, pinned BEFORE their runs

Written by the 124th vir head after the green (bf-187, crc32_v1_value) and before either red ran.

| red | object | pinned outcome |
|---|---|---|
| (a) the table mutant | attempts/CrcSpecMutA.lean, written by tools/mk_crc32v_reds.py: CrcSpec.lean with the generated table inlined and crc_table[1] 0x77073096 → 0x77073097 (row 553's control entry) | `saltbuild EXIT=1` with **ONE error, at :166** (`theorem table_ok`, the kernel decide over Fin 256), and no other. The catalogue checks (CV2) and the round lemma (CV4) do not read the table, so they stay green. |
| (c) ADDED after (a) ran (bf-189), before its own run: the witness's mutant | attempts/Crc32ZrunMut.lean: `zrun`'s statement claiming the SPEC's 0xd202ef8d at the zero table | `saltbuild EXIT=1` with **ONE error, at :12** (the `decide`), and no other. |
| (b) the zero-table refutation | Brownfield/RefuteCrc32V.lean: `zrun` (T's S1 run on `wst [0] 256`, fuel 300, stated before the run from T's interpreter's 87 steps), `crc32_value_refuted_zero_table`, `value_notab_false`, and the controls `spec0` and the green instance under htab | **GREEN** (`saltbuild EXIT=0`, 0 errors in both orders, no sorry); zrun, the refutation and value_notab_false each on axioms within propext · Classical.choice · Quot.sound. |

## Row 561 (PREDICTIONS-CRC32-MC CM5), pinned before its run by the 124th head

| red | object | pinned outcome |
|---|---|---|
| CM5 | attempts/Crc32MCMutB.lean, written by tools/mk_crc32mc_reds.py: crc32_mcj_safe's hlen weakened to `≤ Lb + 1` (buf's region one cell short of len) | `saltbuild EXIT=1` with **ONE error, at :146** (the omega that discharges m0's `len ≤ Lb`), and no other. |
