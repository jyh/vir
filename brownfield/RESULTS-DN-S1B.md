# RESULTS-DN-S1B — STATUS-vir row 843, S1b: the STATEMENT LAYER of musl v1.1.2's `__dn_expand` against PREDICTIONS-DN-S1B (pin e6d29649)

Scored 2026-12-06 by the 209th vir head on local branch `brownfield-layer`. **9 of 9 HOLD** (SB7's two parts included). Every
object is green at its first build, and the control reds exactly as pinned. **B1's ASSUMED contract binds every statement:**
`end` and `src` are offsets into base's region, 0 ≤ src ≤ end ≤ its length.

## What is now checked
`Brownfield/GreenDnJ.lean` states, over T's unmodified hardened term, what S2–S4 will prove: `DnClaim`.
- **The precondition:** base a region of bytes, under B1. dest a region of exactly `space` cells, an i32 ≥ 0. end at most
  65,535: the loop counter is a checked i32, so a claim with no bound on end is false.
- **The conclusion:** the closed term returns S1a's `dnSpec` value as an i32, and leaves dest holding the spec's cells over its
  old contents, with base unchanged.

The claim is NOT proved here. What is proved is that it is neither vacuous nor contradicted at four closed stores:
- **D1, D2, D3** (rows 841–842) and **D4**, census case P092, chosen by a rule: the first census case that returns a length and
  writes a byte ≥ 128.
- At each store, by the kernel:
  - the store meets the precondition;
  - the term's own IR run from it ends with exactly S1a's `dnOut`, the return value and every one of dest's cells (`dnOut` is
    the native binary's output there, by S1a);
  - the post's contents at that store read as that same `dnOut`.
- At D4 this includes the byte 128, stored as 128: the term reads the i8 unsigned, as the native binary does.

The skeleton steps one construct of each of T's four musl rules with no new stepping rule:
- `d4`: B1's shared cap, base's cell p and its poison join;
- `d3`: B3's i32 phi, widened by two hand steps as sum_copy does; B4's re-read of dest.addr; movechk's probe of dest's cell;
  B2's offset equality;
- `d31`: the return into the post.

**What B1–B4 add to the typing** (measured before the pin, object-MUSL/dn-typing-843.out):
- 3 state components: B1's 2 Int offsets and B3's i32 phi.
- 0 new typed forms at any B-rule site.
- 3 forms new to all 15 proved typed lifts are musl's own C: signed 64-bit compares and a checked 32-bit shift.

LIMITS:
- The four stores are closed instances. `DnClaim` itself is S2–S4's.
- The smoke lemmas are CPS steps over single blocks, not loop invariants.
- The typing measure is over T's Python AST: an equal form is an equal shape of obligation, not a ported derivation.

## Scores
| id | verdict | evidence |
|---|---|---|
| SB1 | HOLD | Both files equal a fresh regeneration into an empty scratch directory (`cmp` rc 0 each), at the pin and again at scoring. |
| SB2 | HOLD | bf-950 (`Brownfield.GreenDnJ`): `saltbuild EXIT=0` (log line 1317); `Built Brownfield.GreenDnJ (6.8s)`, every other module replayed; 0 errors in both orders; 0 `sorry`; 0 home paths. Its 17 `#print axioms` lines are exactly the pinned declarations. Each names a subset of {propext, Classical.choice, Quot.sound}: `dn_chain` and the four `post` facts [propext]; `bytes_of_nat` [propext, Quot.sound]; the rest all three. The log holds 215 axioms reports in all, the replayed modules' included; none names another axiom. |
| SB3 | HOLD | `dn_chain`, the length example, `dn_default` and `FatDn_subst` elaborate by `rfl` with no `set_option` (bf-950 green; the file sets none at them). |
| SB4 | HOLD | `runD1`–`runD4` are green by `decide +kernel`. D4's run ends with (3, [128, 0]). |
| SB5 | HOLD | `preD1`–`preD4` and `postD1`–`postD4` are green. |
| SB6 | HOLD | `d31`, `d4` and `d3` are green under `vrunVJ`; d3 has exactly the two hand `mopR` steps. |
| SB7 | HOLD | bf-951 (`attempts/GreenDnJRed.lean`): `saltbuild EXIT=1` (log line 1349). Exactly 4 errors, by the alternation in both orders and by plain `error`: lines 30, 41, 52 and 61, the generator's RED-LINES. No abort. |
| SB7a | HOLD (line and form; the step by inference) | The three smoke reds error at their `refine ite_cases` line (column 23, the second `rfl`). The message is ``Application type mismatch … expected to have type S₂.toBool ?m = some ?m``: the goal there was not a branch. The message does not print where the stepper stopped. That it stopped at the removed fact's step is an INFERENCE: each red is its green twin's text less one hypothesis, used at one step only (dest's probe bound; the poison join's test; base's load bound), and each green twin passes the same line. |
| SB7b | HOLD | `postD1_red`: ``Tactic `decide` proved that the proposition … is false``. |
| SB8 | HOLD | 2 logs (bf-950, bf-951). S1 totals 4, the top of its priced 2–4. Wall, from each log's start to its end: 166 s (mostly the queue) and 3 s. |
| SB9 | HOLD | `git diff --name-only --diff-filter=MDR e6d29649^..HEAD` lists 0 files (scored at e6d29649, before this file's commit). |

## Findings carried forward
1. **The claim's bound on end** (pinned in the claim): the loop counter is a checked i32 stepping by 2 while i < end. S3 proves
   the counter in range from MsgLen.
2. **The signed guards and the checked shift** (dn_typing_adds): the stepper's branch simp set names unsigned compares only.
   - for.cond's `i < end - base` is `cmp slt 64`, and so is lor.lhs.false44's guard.
   - if.end24 and if.then36 use `cmp sle 64`.
   - if.end11's offset `(p[0] & 0x3f) << 8` is a checked `shl 32`.

   S3 meets each, b11 among them (already FLAGGED).

## Next
S2: the inner copy loop, b21–b23. Its design starts from strlcpy's hardened block-3 lemmas under PRICE-MUSL-DN-0B ADDENDUM 1's
map, with three edits: the `+ 1` read offset, the dropped NUL tail, and the checked 32-bit counter. The loop invariant is stated
in `TDn`'s form, with dest's contents as `dnPut` of the cells copied so far.
