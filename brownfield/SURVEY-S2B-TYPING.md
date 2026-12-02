# SURVEY — S2-B typing for crc32's cap-var term (route T-LET's third piece): what ⊢₂ refuses, what S2 and S3 read of it

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`, after rows 565 and 567 (crc32's safety and value over the
cap-var term's closed instance). **A SURVEY, not a scored census:** it was read before any prediction was pinned, so nothing here
is a verdict. Every count is `grep -c -F` (or `-E` where named) over this branch's tree, and each zero has a positive control beside it.
It prices the next row and names that row's first probe.

## 1. Where the cap-var term meets ⊢₂ (l2/VIRL2/Typing2.lean, READ, not checked by any tool)
⊢₂ (`HasType₂`, `HasTypeA₂`, `HasTypeL₂`) keeps atoms cap-free:
- `HasTypeA₂.var` needs `hasCap τ = false`;
- `lam` and `fix` need `hasCap τ₁ = hasCap τ₂ = false` and a body under `Mask.empty Δ`;
- a cap is used only as the variable operand of `load`, `store` or `free`, which needs `Γ[n]? = some tcap` and ownership
  `Δ[n]? = some true`;
- `app` needs `Mask.empty Δ`.

The cap-var term breaks these in three ways:
- (a) the dispatcher's state tuple holds both caps, and is passed and projected as an atom (`var` at a cap-carrying type);
- (b) the dispatcher is a `fix` whose argument type carries caps;
- (c) each inserted `letE (ret <projection>)` binds a cap inside the fix body, whose Δ must start empty, and then every block ends
  in an `app`, which needs `Mask.empty`.

So no annotation makes this term ⊢₂-typed. This is Addendum 7's premise, read again at the rules.

## 2. What S2's proof reads of ⊢₂
Typing2.lean defines 7 names: `hasCap`, `Mask.empty`, `Mask.only`, `Split`, `HasTypeA₂`, `HasTypeL₂` and `HasType₂`. Over Sim2,
S2, NoOvf and Infer, only the three judgements occur (HasType₂ 14, HasTypeA₂ 17, HasTypeL₂ 4). `hasCap` occurs 0 times in Sim2, S2
and NoOvf (the control is the judgements, as above). The inline ownership premise `some true` occurs 0 times in Sim2, S2, NoOvf,
NoOvfSrc, Entry, SrcR and Driver3, while `Δ` occurs 37, 6, 8, 7, 4, 3 and 0 times. **Reading:** S2 destructures the judgement and
threads Δ, but it uses no cap-freeness, mask or ownership fact. A copy of Typing2 that WEAKENS those three definitions while keeping
every constructor's arity (`hasCap` read as `false`, `Mask.empty` as `True`, and `Split` given a `both` case so a cap can be shared)
should let S2's proof re-run under renames alone. That is a hypothesis, and §4's probe tests it.

## 3. What S3 reads of ⊢₂ — the part Addendum 7 did not price
⊢₂ occurs in 9 S3 files (Contain 1, Cross3 1, Driver3 2, DriverN 1, Entry 5, NoArith 1, NoFault 1, Proved 1, SrcR 3) and in
compiler/VIRC's Compose 2 and Driver 2. The driver chain is FIXED to the router's shape. SrcR's `drv_iter_R` and `driver_x86_R`
take `HasType₂ [tcap] [true] e tcap`: Γ₀ is ONE cap, and the result is a cap. `[tcap]` occurs 32 times in Entry, 18 in Driver3 and 9
in compiler/VIRC/Driver. crc32 needs Γ₀ = `[tcap, tcap]` and a `bits 64` result. S2's own lemmas are general in Γ and Δ (SrcR calls
`s2_init [tcap] [true] e tcap …`), so the specialisation sits in S3's entry and driver, not in S2.

## 4. The price, restated (estimates, not measurements), and the first probe
CENSUS-S2B's route T-LET priced the typing as Addendum 7's item 1 (15–45 builds). After §3 the x86 edge for crc32 has three parts:
- (i) the TypingB copy and S2 under renames: Sim2, S2, NoOvf, NoOvfSrc and Infer, 125,452 B;
- (ii) a decidable TypingB checker, or T's annotations, for a 16 KB body;
- (iii) S3's entry and driver generalised to n caps and a non-cap result (the nine files in §3, 110,634 B, plus Compose and Driver,
  15,762 B).

(i)'s cost turns on §2's hypothesis. (iii) is new work, not a copy.

**The first probe, which is the next row:** TypingB.lean (Typing2 with the three definitions weakened, arities kept) and Sim2B.lean
(Sim2 under the renames HasType₂→HasTypeB and so on), built as one target. The prediction to pin before it: 0 proof edits beyond
the renames, in 1–3 builds. If it holds, (i) is a mechanical copy. If proof edits are needed, their count is the real rate for (i)
and (iii).

## Limits
- §1 is a reading of the rules, not a run of a checker. There is no decidable ⊢₂ checker in the tree (Infer's `inferT` reads a type
  back from a given derivation).
- §2's zeros are text counts. A use through definitional unfolding (`simp` or `decide` seeing `Mask.empty` inside a goal) is
  invisible to them, and §4's probe is the test that can see it.
- S3 was not read beyond the `[tcap]` and ⊢₂ counts and SrcR's two statements.
