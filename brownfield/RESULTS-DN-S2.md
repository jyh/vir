# RESULTS-DN-S2 — STATUS-vir row 844, S2: musl v1.1.2's inner copy loop, scored against PREDICTIONS-DN-S2 (pin 539e0a79)

Scored 2026-12-06 by the 210th vir head on local branch `brownfield-layer` (nothing pushed: row 523's hold).
**5 of 8 HOLD; SC2, SC6 and SC7 are FALSE as pinned.** Two errors at the first build were in my own bookkeeping text; one red
error landed two lines below its pin. The loop lemma is green at df452fcc.

**B1's ASSUMED contract binds every statement:** `end` and `src` are offsets into base's region, 0 ≤ src ≤ end ≤ its length.

## What S2 establishes (bf-953, df452fcc)
- **`Brownfield.DNV.d21`, row 844's loop.** Start at T's block 21 (`--j`) with:
  - k + 1 trips left, where j = k + 1 < 2^31;
  - p the label's read offset;
  - dest holding `w`, with d = its length.

  musl v1.1.2's hardened term then reaches block 27 with p = P = p + k + 1 and d = D = d + k + 1. dest holds
  `w ++ dnCells base p fb k ++ [dnTail (fb (base + P))]`: base's cells p + 1 … p + k, then '.' after a nonzero byte or 0 after a
  zero byte. The premises are P < Lb, D ≤ Ld and `Bytes base Lb fb`. Block 27's triple is a premise (CPS); S3 supplies it.
  Each block was stepped by the J stepper:
  - `d22`: block 22, by `vrunVJ` alone;
  - `d23`: block 23, with its two let-bound selects split by the new `letIte_cases`;
  - `d21` itself: block 21's test.

  The checked decrement is one hand `mopR` per case, by the new `decNsw32`.
- **Axioms:** each of the 9 `#print axioms` lines is within {propext, Classical.choice, Quot.sound}. `rd_z` uses none, and
  `zt_ne` uses propext only.
- Not proved here: the loop's entry (block 20 sets j := *p + 1) and its exit onward. Those are S3's, and S4 assembles DnClaim.

## Scores
| id | verdict | evidence |
|---|---|---|
| SC1 | HOLDS | The red file was `cmp` 0 against a scratch regeneration at the pin. At scoring it is `cmp` 0 against a regeneration from df452fcc's green text (it was regenerated after the fix: one line, d21_noRange's copy of the cells bullet). |
| SC2 | **FALSE as pinned** | bf-952 at the pin 539e0a79: `saltbuild EXIT=1`, 2 errors, neither in a stepped block. (1) In `decNsw32`'s `show` I wrote the constant at `Width.w32.n` beside a `BitVec 32` J, so no `HAdd` instance exists (33:17), and the `show` then hit maxRecDepth (32:2). It now writes `BitVec.ofNat 32`, as `add1_32` does. (2) d21's cells bullet: `simpa only […, List.cons_append]` left `[] ++` (173:6); `List.nil_append` is added. Both were fixed at df452fcc. **bf-953** at df452fcc: `saltbuild EXIT=0` (GreenDnJ2 3.6 s), 0 errors in both orders, 0 `sorry`, 0 home paths, 9 axioms lines within the three. `d22` and `d23` were already green at bf-952, with the same text. |
| SC3 | HOLDS | No stepping rule beyond `letIte_cases`. `d22` has no hand step. d21's hand steps are the decrement's `mopR` (one per induction case); d23's are its two `letIte_cases`. |
| SC4 | HOLDS | `d21` has no `ite_cases`: block 21's `j − 1 ≠ 0` test was decided by `vstepV`'s simp and `vomega`, from the trip count in context. |
| SC5 | HOLDS | `d23` is green. Two of its four arm pairs close by `absurd (hc.symm.trans hc')`: the two selects' Booleans are one term. `zt_ne`/`zt_eq` read the Boolean back in the other two. The stored '.' and 0 matched `dnTail` by `rfl`; the `(congr 1; decide)` fallback never ran (the linter says so twice, a warning). |
| SC6 | **FALSE as pinned (one line)** | bf-954: `saltbuild EXIT=1`, **exactly 3 errors** in both orders (3 of form `file:l:c: error`, 0 of `error: file:l:c`), no abort. The lines are **31**, 53 and 87; pinned were **29**, 53 and 87. |
| SC6a | FALSE (line); the cause is consistent, by inference | `d22_noLd` errs at 31:54, the first `rfl` argument of `jDn …`: "Application type mismatch: The argument rfl … expected … `Atom.eval ?m = some (… 21 …)`". Its jump atom is an unassigned metavariable, so the goal was not a jump. The pin named the `exact` line, two lines up (a seat card: a rfl-filled implicit moves the error to the next argument). That the stepper stopped at dest's probe load is an INFERENCE: the green twin differs only in hdL, which only dest's bounds use, and the probe is dest's first access. Lean prints no goal there. |
| SC6b | HOLDS | `d23_dotAlways` errs at 53:92 in the zero-byte arm only: "Tactic `decide` proved that the proposition ↑(BitVec.setWidth … 0#…).toNat = 46 is false". |
| SC6c | HOLDS | `d21_noRange` errs at 87:79 in the succ case only: "omega could not prove the goal", with the counterexample range `2147483648 ≤ c ≤ 4294967295`. The zero case's decrement (line 74's twin) holds, because j = 1 there. |
| SC7 | **FALSE** | 3 logs, not 2: bf-952 (the failed pin build), bf-953 and bf-954. S2 stands at 3 of its 4. |
| SC8 | HOLDS as worded | `git diff --name-only --diff-filter=MDR 539e0a79^..HEAD` lists 0 files: no file that existed before the pin was modified. **Disclosed:** two of the pin's own files (GreenDnJ2.lean, GreenDnJ2Red.lean) were edited after bf-952, at df452fcc (`git diff --name-status 539e0a79..HEAD` reads M on both). |

## FINDINGS
- **The J stepper does not step a let-bound select** (`let x := if b then ret c₁ else ret c₂`) unless it is T's poison join.
  StepW4 had the rules (row 823); `letIte_cases` (GreenDnJ2) packages them for a value proof. musl's `?:` is the first use in
  a J-form proof. It is a reusable lemma, not a new stepping rule.
- **A pre-existing home path on this branch, not from this row:** brownfield/logs/bf-356.log and bf-357.log (local commit
  9d12de49, 2026-12-04) carry one LEAN_PATH trace line each with a home-directory path. They are on brownfield-layer only (master has 0). They are
  owed to the push-time paths scan of this branch; nothing is pushed. bf-952's own trace line was redacted before its add.

## Logs
bf-952 (EXIT=1, the pin's build), bf-953 (EXIT=0, green), bf-954 (EXIT=1, the 3 reds). The S2 price is 4 logs (ADDENDUM 1),
and 3 are used.
