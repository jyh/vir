# PRICE-MUSL-M2-VERSIONS-V112 — STATUS-vir row 878: M2's version theorem against upstream's v1.1.2, at L2 and then at x86 (no Lean in this row)

Written 2026-12-07 by the 237th vir head on local branch `brownfield-layer`. PRICE-MUSL-M2-X86 left it "not priced here": A1
and B1 each compare the agent-written fix with the release that shipped the fix, at x86, because an L2 theorem relates the two.
M2's only L2 version theorem is `dn_versions_m2`, against v1.1.1 (the bug), and no theorem relates M2 to v1.1.2 (upstream's
fix). Since row 877 both have a closed, grounded x86 statement with a closed main side at D4, so only the relation is missing.
**ASSUMED (B1, T's ONE-REGION rule), with every count:** 0 ≤ src ≤ end = len(msg).

## Measured first: where M2 and v1.1.2 meet the same post (tools/dn_m2_v112_census.py, logs/dn-m2-v112-census.out)
The script compares v1.1.2's spec mirror `dn_spec.spec` (checked against v1.1.2's native binary on the 611 census cases, row 843)
with M2's `dn_spec.specM2` at its proved fuel `boundM2` (checked against M2's native object on 616 cases, row 864). `PostDn` fixes
the return value AND dest's written cells, so two outcomes agree only when (ret, written) are equal. No build; it ran in 1 s.

The candidate domain **BACK2**, read along v1.1.2's own walk, has three clauses. A case outside it is classed by the first
clause it breaks:
- **FWD:** every pointer v1.1.2 follows inside the message points strictly back (j < p). M2 refuses any other.
- **BOUND:** v1.1.2's walk ends before its iteration bound (end + 1) // 2 runs out. M2 has no counter.
- **CLAMP:** no label is refused by v1.1.2's room (cap 254) that M2's room (cap 256) would accept.

| population | cases | IN (agree / differ) | FWD | BOUND | CLAMP |
|---|---|---|---|---|---|
| census + EXTRA (musl_fix_candidates.cases) | 616 | 580 / **0** | 33 (23 agree, 10 differ) | 1 (differs) | 2 (differ: T3, T4) |
| random, seed 861, lengths 1..48 | 200,000 | 194,714 / **0** | 4,651 (3,290 agree, 1,361 differ) | 635 (33 agree, 602 differ) | 0 |
| constructed, one per clause | 3 | — | K-FWD differs | K-BOUND differs | K-CLAMP differs |

- **Inside BACK2: 0 exceptions** over 195,294 cases. M2's spec at boundM2 ended on every case (0 `None`).
- **The census is red-able.** Each mutant drops one clause, reading that class as inside, and each reds: drop-FWD 1,372
  exceptions, drop-BOUND 604, drop-CLAMP 3. The CLAMP clause is reached only by the census's T3/T4 and the constructed case,
  because the random population's names are at most 48 bytes. This is stated, not hidden.
- **What each clause separates (the version finding, at the model):**
  - **FWD: M2 is STRICTER than v1.1.2.** v1.1.2 returns a name through a forward pointer where M2 returns −1. This happens
    on 4 census cases and 327 random ones (K-FWD = census EXTRA X4: v1.1.2 returns 2, M2 −1).
  - **BOUND: M2 is MORE PERMISSIVE than v1.1.2.** On 5 random cases, v1.1.2's counter refuses a name that M2 returns. On
    597 more, both return −1 with different cells, and 33 agree (the random class's 635). At K-BOUND (= census EXTRA X1, a
    label and a pointer back to it), v1.1.2 stops at its counter with 2 cells, and M2 at its room with 10.
  - **CLAMP: M2 is MORE PERMISSIVE than v1.1.2** at names of 255–256 cells (T3: v1.1.2 −1 after 192 cells, M2 257 with
    256). The clamp is upstream's own choice (254), and M2 keeps v1.1.1's 256.
  So neither program's outcomes contain the other's. The theorem below is a statement ON a domain, as `dn_versions_m2` is
  for v1.1.1.

## The theorem it prices
`dn_versions_m2_v112`: under B1, SpaceOK, MsgLen and Bytes, wherever `DNS.dnBack2 msg en src space = true`, v1.1.2's closed
hardened term and M2's meet the SAME post, `PostDn … (DNS.dnSpec msg en src space)`. v1.1.2's side is `dn_total` (no domain
needed). M2's side is `dnM2_claim` at fuel n = (en + 1) / 2, fed by a spec lemma `dnSpecM2_of_dnSpec`: inside BACK2, M2's spec
at that fuel is `some (dnSpec …)`. No fuel monotonicity is needed, since `dnM2_claim` takes any n with its spec premise.

## The steps (ESTIMATES in logs; the template's actual beside each)
| step | what | logs | template's actual |
|---|---|---|---|
| L | Brownfield/DnVersionsM2V112.lean by hand from DnVersionsM2.lean (215 lines, 15 declarations). `back2`/`dnBack2` (back1 with v1.1.2's bound: fuel 0 is `false`, the BOUND clause; the room test against cap 254 with a `false` where cap 256 would accept, the CLAMP clause; `j < p` as back1). `walkM2_of_walk` with walkM2_of_walk1's tactic skeleton: one induction, `split_ifs`, the same four closers, plus one `omega` for 254 ≤ 256. `dnSpecM2_of_dnSpec` and the theorem. Three outside facts by `decide` (K-FWD = `mX4`, K-BOUND, K-CLAMP), and witnesses at D2 and D4. The red: three controls, each at one pinned site. Before the pin: the Lean `dnBack2` against the Python `back2` on the 616 cases, by kernel examples or #eval. | 2–4 | row 865 step 4: 2 (bf-1026 green at the first build, bf-1027 the 3 reds) |
| X | The x86 version theorem, GENERATED from X86Dn.lean's and X86DnM2.lean's binder lists, in the form of tools/mk_sudo_b1_x86j_s4.py's Item5X86Bj (67 lines). Under BACK2, every terminating run of each program's compiled code returns v1.1.2's spec value (or takes the resource exit). M2's `hSpec` is discharged by `dnSpecM2_of_dnSpec`. The value is tied to r through each side's TripleH (B1's form had a fixed value `vT`, so this composition is new: one probe). | 2–5 | row 770 stage 2: 2 (bf-679, bf-680); row 771 stage 2a: 2 (bf-683, bf-684) |
| **total** | | **4–9** | 4 (the two templates' L and X together) |

## What would show the price wrong
- **The Lean `dnBack2` disagrees with the Python `back2`** on any census case. The pin would then rest on a mirror of a
  different predicate. So that check runs before the pin.
- **`walkM2_of_walk`'s case split does not close with the template's closers.** v1.1.2's `walk` returns `(-1, out)` where
  `walk1` returned `some (-1, out)`, so every closer meets a `some` on one side only. One added `simp` per branch is the
  likely cost (+1–2 logs).
- **X's composition costs more than a conjunction.** Tying the x86 value to r goes through `Atom.eval` of the source run's
  `ret` atom, as X86WitDnRun's `of_endB` does for one instance. If that needs a new generic lemma, re-price X before its pin.

## Limits
- Models, not native: the counts are the two spec mirrors', each checked against its own native binary (v1.1.2: 611 cases,
  row 843; M2: 616, row 864). No native run of M2 beside v1.1.2 is in this row.
- The random population cannot reach the CLAMP band (names up to 48 bytes).
- BACK2 is a Bool along v1.1.2's walk, decided per input, as `dnBack1` is. It is not a closed-form description of the inputs.
- Not priced: a CLASS theorem for each clause (e.g., "M2 returns −1 at every forward pointer"); the census's counts are
  enough for the packet's prose.

## Recommendation
Take L, then X, as rows 880 and 881 (P2, every build through ../saltbuild.sh at PRIO=P1), each pinned blind with its red, now;
the 15:00 read ask (rows 742/723) is posted at its hour between them. M2's packet part 5 would then carry both comparisons, as A1's and B1's do: against the
bug (v1.1.1, `dn_versions_m2`) and against upstream's fix (v1.1.2, this theorem), with the three-way difference above in its
prose.
