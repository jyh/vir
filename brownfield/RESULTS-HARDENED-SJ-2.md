# RESULTS — STATUS-vir row 743, sum_copy's stage 3 (pinned bf5538d): SW2 FALSIFIED at the first build

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (bf5538d); the objects, committed
before any build; bf-548 (RED; its LEAN_PATH trace redacted to the earlier logs' form). The red SW3 was not built (no green file).

| id | measured | verdict |
|---|---|---|
| SW1 | SrcSfj and SrcTypedSfj `cmp` 0 against the dry run. | **HOLDS** |
| SW2 | bf-548: `saltbuild EXIT=1`, **2 errors** (`^error:` form), `y0R` and the claim on `sorryAx`; every other block lemma green (y4R included: both `srcR_pj` steps at the counted positions took, and all 32 fill steps took). | **FALSIFIED** |
| SW3 | Not built. | **NOT REACHED** |
| SW4 | 1 log (bf-548); no pre-existing file modified. | open |

## The cause (read from the log and the term; nothing re-tried yet)
Both errors are y0R's two jumps after the `16 < n` test (:213:43 and :215:58, `Application type mismatch` at the first `rfl` of
`exact jF (y1R R p pb n n 0 0 σ hσ) rfl rfl` and of its `y2R` twin): they name the ENTRY store `σ hσ`, but after T's 16 fill
stores the run's store is the last one the store steps introduced (each `vstepRS` store step introduces a store and its
`σ'.R = R` fact, as y4R's `rename_i n1 σ' hσ' n2` shows for its one store), so `jF`'s `SrcInRange (.app FatF a', σ)` cannot meet the
goal. **The fix:** `rename_i σf hσf` after the 32 fill steps, and `σf hσf` in both jumps (SRF is `∀ σ, σ.R = R → …`). A design miss
of mine: the fill changes the store the jumps must name, not only the steps before them.
