# RESULTS-UNESC-W-X86-WIT4 — STATUS-vir row 830 step B: the W twin's four x86 statements applied at one instance, every premise closed but the source run

Scored 2026-12-06 by the 203rd vir head against PREDICTIONS-UNESC-W-X86-WIT4 as pinned (01c3959b). Three logs of record, bf-930
(green), bf-931 and bf-932 (reds), after one declared probe (bf-929). **Five predictions HOLD. B2 is PARTLY FALSE:** its own
claim holds, and the clause I added about the imports' lines is false (below).

**DECLARED (the helm's condition, @130,049,419):** under `--in-tag` the caller's pointer array holds TAGS, not addresses, at x86
too, so the program is not byte-for-byte sudo's caller.

## Verdict
- **All four W x86 statements apply at one instance with every named premise closed** (Brownfield/S2B/X86WitUw.lean, namespace
  `Brownfield.S2BUw`). The instance is ts = [1, 2], s1 = "a", s2 = "b":
  - the store is four regions: NewArgv (0, 1, 2, 0), call (4 zero cells, sizeW 1 1 [1, 2] = 4), s1 (97, 0) and s2 (98, 0);
  - the layout is X86WitW4's, with the live range raised to 0x79000000;
  - the machine writes the four nonzero live cells and the eight argument words.
  - `unesc_w_x86j_value_u4` and `unesc_w_x86j_out_u4` apply X1 and X2 with CodeUw's code facts. `unesc_w_x86j_value_code_u4`
    and `unesc_w_x86j_out_code_u4` apply the `_code` statements with `hbuf : 35 ≤ 64`.
  - Only the source run (`Steps₂ … (.ret a, σ')`, `Atom.eval a = some w`) stays a hypothesis in each.
- **The store needed one generic lemma beyond StoreUnion:** `region_setW` (a region with one cell set is still a region).
  StoreUnion gives only constant-filled regions, and three of W's four regions hold nonzero bytes.
- **The two reds show both premises are load-bearing.** One word too high for env0 fails driverCallUw's `hi` (the argument words
  end past envTop). One cell short in call fails `hLc` in each of the four applications.
- The kernel decides it all in seconds: X86WitUw built in 2.5 s (9.5 s for the whole log), and the probe was green at its
  first build. The price said 3 to 6 logs; step B took 4.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| B1 | bf-930 `Brownfield.S2B.X86WitUw`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; 0 lines naming a timeout or heartbeats; `Built Brownfield.S2B.X86WitUw (2.5s)` | **HOLDS** |
| B2 | bf-930 carries X86WitUw's 8 own axiom lines (`S2BUw` named in each), each `[propext, Classical.choice, Quot.sound]`: **holds**. The added clause, "it carries none of its imports' lines": **FALSE**. The log carries 552 more `depends on axioms` lines, from the 144 imports it shows as `Replayed` | **PARTLY FALSE** |
| B3 | bf-931 `attempts/X86WitUwRedL.lean`, after bf-930: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **315:11**, "Tactic `decide` proved that the proposition `BitVec.toNat layUw.env0 + 8 * […].length ≤ BitVec.toNat layUw.envTop` …" (driverCallUw's `hi`). No abort | **HOLDS** |
| B4 | bf-932 `attempts/X86WitUwRedS.lean`: `saltbuild EXIT=1`; FOUR errors (`:L:C:` 4, `^error` 0) at **335:20**, **343:20**, **351:20** and **358:20**, each "Tactic `decide` proved that the proposition `sizeW 1 1 [1, 2] = ↑LcUw` is false". No abort | **HOLDS** |
| B5 | `git diff --diff-filter=MDR --name-only 01c3959b^ 01c3959b` printed nothing | **HOLDS** |
| B6 | 4 logs for step B: bf-929 (the probe), bf-930, bf-931, bf-932. The price said 3 to 6 | **HOLDS** |

## B2's miss (disclosed here, where it is scored)
The memory card I cited in B2 itself says never to predict an import's lines as present OR absent, and to predict the
target's own lines only. I wrote "none" and cited the card for it. That is the card's own rule broken by a citation of it: I
recalled the card and did not open it. The prediction's derived part (the 8 own lines, keyed on the namespace) holds. The
clause was not derived from anything.

## Limits
- ilen15 is x86lean's coarse length model: every non-branch instruction counts as 15 bytes, as in every witness here.
- **The four x86 statements are still OPEN.** Each is applied here with every premise but the source run. Step R supplies the
  run: one `endB (run₂ N cfg) = true` by `decide +kernel`, N about 900 from step M's 805 steps. The kernel's per-step cost for
  W is unmeasured. Step G then regenerates the hardened headline list and grounds all four.
- The `def`s carry the linter's "is a proposition; use `theorem`" warning, as X86WitW4's do. The form is kept so that step R's
  closed applications read the same way as the c-ares whole's.
