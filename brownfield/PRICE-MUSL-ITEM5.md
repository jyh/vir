# STATUS-vir row 859, second half: musl's packet PART 5 and the TERMINATION GAP at L2 — PRICE (no Lean)

Written 2026-12-07 by the 220th vir head on local branch `brownfield-layer`, after row 859's first half (packets/PACKETS.md's musl
section, parts 1–4). Nothing here is a prediction; each step's PREDICTIONS file is pinned before its first Lean.
**B1's ASSUMED contract binds every statement:** `end` and `src` are offsets into base's region, 0 ≤ src ≤ end ≤ its length.

## The two gaps (PACKETS.md, musl, parts 4 and 5)
- **(a) Part 5 is not proved.** "Nothing changes off the bug" for v1.1.1 → v1.1.2 must state the fix's two further changes as
  exceptions (RESULTS-MUSL-NATIVE, its FINDING): CLAMP (254 for 256) and BOUND (a finite walk of more than ⌈(end − base)/2⌉
  iterations is refused, case T11).
- **(b) The hang half of part 4 holds at instances only.** `dn_claim : DnClaim` is a `Triple`: no reachable configuration
  faults, and every reached `ret` meets the post (l2/VIRL2/Logic.lean, `def Triple`). It says nothing about a run that never
  returns, so it does not say v1.1.2 stops. v1.1.2's stopping is checked at S1b's four stores (`runD1`–`runD4`,
  GreenDnJ.lean:178, :201, :220, :243), and those run T's LOWERED term (`runIR … (lowerT …)`), not the ⟶₂ run that `Triple`
  and DNH's `v1_diverges_D3` speak about; at x86, at D4 (rows 856, 858).

## The domain of part 5, read from the code and CHECKED (tools/dn_item5_domain.py, output tools/dn_item5_domain.out)
v1.1.1's room test is `j > space` with space clamped to 256, and space never shrinks; v1.1.2's is `j > dend − dest` with dend
at the clamp 254, so its room shrinks as dest advances; the jump, refusal and terminator branches are the same text. So the two
walks take the same steps as long as every label v1.1.1 copies fits what v1.1.2 has left, and v1.1.2's counter has not run out.
**The domain:** *v1.1.1's walk ends (a zero byte or a refusal) within (end + 1) / 2 iterations, and every label it copies keeps
|out| + b + 1 ≤ min(space, 254).* Off it, the first clause that fails names the class: a copy past space (OVERFLOW), a copy
past 254 within space (CLAMP), an end after (end + 1) / 2 iterations (BOUND), no end (HANG). HANG and BOUND are ONE clause.

The check, on the census's 611 cases (11 targeted, 600 drawn), against the NATIVE classes of run 3 (rc 0, 0 failures):
- C1, the class: predicted equals the census's on every case, both count lines included (TARGETED AGREE 6 · BOUND 1 · CLAMP 2 ·
  HANG 1 · OVERFLOW 1; POPULATION AGREE 585 · HANG 12 · OVERFLOW 3).
- C2, the v1.1.1 mirror against native v1: return value and dest cells equal by the census's hash on all 9 printed v1 returns.
- C3, the two mirrors: in the domain (591 cases) walk1 equals v1.1.2's spec mirror (tools/dn_spec.py, S1a's) on value and cells;
  off it, on the 3 cases where v1 returns (T3, T4, T11), they differ.
- Controls, each rc 1 at its predicted case: `--mutant nobound` (T11 reads AGREE), `--mutant clamp256` (T3 and T4 read
  AGREE), `--mutant v1room` (v1.1.1 given v1.1.2's room test: T1 and the population's 3 overflows read AGREE).
- Limits: the census's messages (at most 12 bytes drawn, 257 targeted, a 10-byte palette); C2 reads v1 natively only on the 9
  printed returns (on the 585 drawn AGREE cases v1 = v2 natively, and S1a checked v1.1.2's mirror there). The domain is a
  reading checked on these cases, not a theorem; P5b below proves its half that matters.

## Why (b) changes how (a) should be built
- **A partial part 5 is BLIND to HANG.** v1.1.1's `Triple` holds VACUOUSLY on a diverging input, so dropping the HANG half of the
  clause would leave a partial statement TRUE: it would read "nothing changes" exactly where the fix turned a hang into −1.
- **The domain supplies the measure.** v1.1.1 has no counter, so its value proof cannot induct on one (S3's `walk7` inducts on
  v1.1.2's counter fuel); the clause "ends within n iterations" gives the induction the spec's own fuel. A proof by that
  induction TERMINATES the run as it goes; only `Triple`'s form discards it.
- So with a total twin of `Triple` built first, part 5 is TOTAL on its domain (both versions RETURN the same value), and each
  exception's necessity comes from the theorems at closed arguments: no closed kernel run of either term, which at T3/T4 (257-byte
  messages, about 256 copied cells) is the one risk item in (a) without it.

## (b) The total statement: price
`TripleH P e Q := Triple P e Q ∧ (∀ σ σf, P σ → Store.Disj σ σf → Store.WF (σ ⊎ σf) → ∃ a σ', Steps₂ (e, σ ⊎ σf) (.ret a, σ'))`.
Measured for its cost: the proofs of DnClaim touch `Triple` only through TDn, goDn/goRDn/jDn, J2's `letIte_cases` (over StepW4's
`letIte_true_rule`/`letIte_false_rule`), `ite_cases`, `ret_rule'` and the stepper (`Triple` occurs 8, 3, 0 and 2 times in
GreenDnJ, J2, J3, J4: DnClaim, TDn, the three jump helpers, `letIte_cases`, and the two witnesses' statements). The stepper applies
about twelve rules: `letRet_rule`, `mopR`, `ite_true_rule`, `ite_false_rule`, `ld1`, `ldL`, `ldR`, `stR`, `freeR`, `ite_both`
(Stepper.lean:158–168, StepperV.lean:46–55), `letIteT_rule` (S2B/StepJ.lean) and `pure_step_rule` under `enter`/`jump_congr`.
The forward run lemmas a halting twin needs exist: `Steps₂.trans` and `Steps₂.letE` (l2/VIRL2/Adequacy2.lean:10, :15).

| part | what | estimate |
|---|---|---|
| H1 | **The halting twin of the rule set:** `TripleH`, each rule above and `ite_cases`, `letIte_true_rule`, `letIte_false_rule`, `ret_rule'`, `enter`, `enter_default`, `jump_congr` restated for it (Triple half by the plain rule, the halting half by `Steps₂.trans`/`Steps₂.letE`), and the macros `vstepVH`/`vrunVJH` in their own namespace (the template-twin form). A probe of 3 rules (letE, ld1, pure_step) first. | 150–300 lines, 2–4 builds |
| H2 | **DnClaim's proof against it:** TDnH; GreenDnJ–J4's proof text REGENERATED by an alignment script (Triple → TripleH, the twin namespace opened), not retyped; hand edits only where a proof unfolds `Triple`. | 0–40 hand lines, 2–5 builds |
| H3 | **`dn_total`:** DnClaim with `TripleH` (every run under B1, SpaceOK, MsgLen returns `dnSpec`'s value); and at D3, v1.1.2 RETURNS on ⟶₂ beside DNH's `v1_diverges_D3` (the hang's pair on one semantics). | 20–60 lines, 1–2 builds |
**(b) ≈ 170–400 lines, 5–11 builds.** A numeric fuel bound in end − base (`run₂`, Step2.lean:75) is NOT priced: "returns" is the
gap's claim; a bound is a later, optional strengthening.

## (a) Part 5: price (built against H1's twin)
| part | what | estimate |
|---|---|---|
| P5a | **v1.1.1's spec `walk1`** and the domain's two clauses in Lean (generated by tools/dn_spec.py given a v1.1.1 mode), checked against native v1 by `decide +kernel` on the census's v1 returns (S1a's form), and C1–C3 above re-run on the generated text. | 1–2 builds |
| P5b | **The spec relation:** in the domain, `walk1` at fuel (end + 1)/2 equals `dnSpec` (induction on the fuel, the two walks in step, the invariant \|out\| ≤ min(space, 254)), plus fuel monotonicity for a walk that has ended. | 80–150 lines, 1–3 builds |
| P5c | **v1.1.1's value, total, on its OWN hypotheses** (it ends within some n, no copy past space): over T's hardened v1.1.1 term (28 labelled IR blocks + entry, against v1.1.2's 32; its lifted term 65,304 B against 95,549 B). S2's copy loop ported (same C text), S3's walk with the induction on the spec's fuel, S4's entry with the 256 clamp (the C text has no `dend`, so S4's probe of dest's last clamped cell should have no counterpart: read T's v1.1.1 blocks before the pin). | 700–1,100 lines, 7–13 builds |
| P5d | **`dn_item5`:** both versions, total, the same post `PostDn … dnSpec` on the domain: P5c + P5b + `dn_total`, by rewriting (sudo's IL4 form). | 20–50 lines, 1 build |
| P5e | **Each clause is necessary:** OVERFLOW by `v1_refuted_D1` (exists); CLAMP at T4 and BOUND at T11 by P5c and `dn_total` at those arguments with the spec decided (v1 returns 256 and 2, v2 returns −1); HANG by H3's pair at D3. | 40–100 lines, 1–2 builds |
**(a) ≈ 840–1,400 lines, 11–21 builds.** The measured analogy: v1.1.2's whole arc to DnClaim spent 21 logs (R 2, H 4, S1 4, S2 3,
S3 5, S4 3) for GreenDnJ–J4's 1,231 lines; P5c is S2–S4 again on a smaller term, by port where the text is shared.

## Recommendation (the default this head takes; reversible)
**(b) first: H1's three-rule probe, then H1–H3; then (a) in the order P5a, P5b, P5c, P5d, P5e, against the twin.** (b) closes the
packet's own stated gap for the patched code on every input, and it turns (a) from a partial statement blind to the hang into a
total one whose exceptions are witnessed by theorems. Total ≈ 16–32 builds. Row 861 (the agent-written fix) follows (a).
The other arm, (a) partial first: cheaper by H1–H3 only if every rule twin turns out free, and its HANG clause would need a
sentence saying the statement holds without it.

## What would show this price wrong
- H1's probe finds a rule whose halting half needs more than its Triple proof plus `Steps₂.trans`/`.letE` (a rule that proves
  the Triple half by inverting EVERY run, with no forward run to reuse).
- P5c needs an induction other than the spec's fuel (the domain's clause did not carry the measure into the term's loop).
- P5a's Lean `walk1` disagrees with C1–C3 on any census case (the Python reading would have been wrong where the code is not).

## Limits
- L2 only. Part 5 at x86 for musl is not priced (sudo's and c-ares's were separate rows).
- MsgLen (end ≤ 65,535) stays in v1.1.1's precondition so both versions share one precondition (sudo's form), although v1.1.1
  has no counter. B1 is assumed for both.
- The estimates are ranges by analogy with the measured arcs above, not measurements of these proofs.

## ADDENDUM 1 (the same head, after reading the three probe rules; lowers H1's risk, changes no figure)
Each rule's halting half needs the run to TAKE its step, and the rule's own `Triple` premise supplies that: `Faults c` is
`¬ c.1.IsTerminal ∧ ∀ c', ¬ Step₂ c c'` (l2/VIRL2/Step2.lean:26), and `Triple`'s first clause at `c` = the start (`Steps₂.refl`)
says the start does not fault. So at a non-terminal start a step EXISTS, and the inversion each plain rule already uses
(`step₂_letE_inv`, `hdet`, the load/store rules' own) says where it lands; `Steps₂.step` then prefixes the successor's halting.
No forward-step constructor is needed. H1's probe should test exactly this on `letE_rule`, `pure_step_rule` and `ld1` (which
is `pre_conseq` over `ldR`, Stepper.lean:110–114, so its twin needs `pre_conseq`'s and `ldR`'s).

## ADDENDUM 2 (2026-12-07, the 228th head; changes no figure)
Row P5d was built without "rewriting": P5c's claim at r := `dnSpec …` meets P5b's `dnSpec1_dom` directly, and the room lift is
`fits1_room_mono` (44 proof-bearing lines, 1 build green at its first run; RESULTS-MUSL-ITEM5-P5D).
