# RESULTS — STATUS-vir row 722 cares_count stage 1: a TypingB derivation for cares_count's cap-var term (PREDICTIONS-CARES-COUNT-TYPED, pinned cafd3b6)

Scored by the 169th vir head on local branch `brownfield-layer`. The order: the pin with the tool (cafd3b6); TypedKv.lean written
once by the tool, cmp-equal to the pre-pin dry run, committed before any build (a8c0bf9); bf-426.

**`Brownfield.S2BS.kv_typedB` is GREEN at the first build** (bf-426: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
TypedKv 1.2 s): `HasTypeB [tcap] [true] eTyK (.base (.bits .w32))` over c-ares 1.11.0's cares_count cap-var term (the VULNERABLE
count), its seven loads and its `bits 32` result, on **[propext]**.

| id | measured | verdict |
|---|---|---|
| KT1 | `lift_tyK` by `rfl`, [propext]. | **HOLDS** |
| KT2 | `git diff --name-only --diff-filter=MDR cafd3b6..HEAD -- '*.lean' tools/` lists 0 files. | **HOLDS** |
| KT3 | `kv_typedB` by `checkT_sound … (by rfl)`, [propext]. | **HOLDS** |
| KT4 | (a) `ctlK_untyped`, (b) `ctlK_pair` `false`; (c) `ctlK_nostore` **`true`**; each by `rfl`, [propext]. | **HOLDS** |
| KT5 | `ownK_untracked` `true`. | **HOLDS** |
| KT6 | `kv_wfB`, `kv_fnOk` by `rfl`, [propext]. | **HOLDS** |
| KT7 | `:= rfl` 3, `:= by rfl` 4, `checkT_sound _ _ _ _ (by rfl)` 1, `set_option maxRecDepth 200000 in` 8: TypedZv's. | **HOLDS** |
| KT8 | 73 lines (≤ 90); 1 build (≤ 2), `ticket P2`; 1.2 s (< 60 s); every printed declaration on [propext]. | **HOLDS** |

**8 of 8 HOLD.** Disclosed at the pin: the tool's counts were first written as estimates; two were wrong and were set from the
derive pass before the pin was committed.

**Next:** stage 2 (statics, env, value transfer) for cares_count, from this row's StaticsZv/EnvZv/TransferZv, pinned first.
