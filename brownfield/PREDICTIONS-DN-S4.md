# PREDICTIONS-DN-S4 — STATUS-vir row 846, S4: DnClaim, musl v1.1.2's whole claim over its hardened term (pinned before its first build)

Written 2026-12-06 by the 212th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**
S4 is PRICE-MUSL-DN-0B's stage S4, priced at 1–4 logs. It proves S1b's `DnClaim` (GreenDnJ.lean:79) from the closed term's
entry through blocks 0–6 into S3's `walk7` (GreenDnJ3.lean:415).

**B1's ASSUMED contract binds every statement:** `end` and `src` are offsets into base's region, 0 ≤ src ≤ end ≤ its length.

## Measured before the pin (no Lean)
**The closed entry, by `tools/splice_entry_cv.py`** (`Brownfield/TL_dn_expand_fixed_mcvj.lean dn_expand_fixed_mcvj FatDn end=en
src=src space=space -- base=base dest=dest`: rc 0, one line, Γ₀ = [CAP_dest, CAP_base] read from the file's header). The closed
term `DNR.eD (DNJ.e_v2 en src space) base dest` is
`.letOp (.m (.ofInt .w32)) [(.const (.int space))] tunit (.app FatDn ⟨0, x, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, base, dest, 0, en, src⟩)`
(x the letOp's `ofInt 32 space`; every other slot 0, the two caps, end and src in the last two). So the entry is ONE hand step
(`mopR` with `ofIntW`, as sum_copy's `eSf'_eq` entry) and then block 0. The first time an argument name was given with its
`ARG_` prefix the tool REFUSED ("an ARG_ was not renamed"); the keys are the bare names.

**Blocks 0–6, printed by T** (`tools/block_tree.py dn_v2_j 0 1 2 3 4 5 6`; CP1 identical to the registered TL file, 32 blocks):

| block | T's text (abridged) | spec clause (`DNS.dnSpec`) |
|---|---|---|
| b0 entry | `cmp slt 32 254 space`; b1, else b2. Both jumps write space.addr := space, end.addr := end, src.addr := src, p := src, i, j, len, retval := 0 | the clamp's test `space > 254` |
| b1 cond.true | cond := 254; b3 | clamp = 254 |
| b2 cond.false | cond := space.addr (= space); b3 | clamp = space |
| b3 cond.end | k := `toIntS 64 (sext 32→64 cond)`; `ite (dest.addr + k = 0)`: no probe, else movechk's probe of dest's cell dest.addr + k − 1; then `ite (p = end.addr)`: b5, else b4; both write len := 0xFFFFFFFF, dend := dest.addr + k | `src = en` → (−1, []) |
| b4 lor.lhs.false | base's cell p + poison join, `ofInt 8`, `cmp eq 8 … 0`; b6 if nonzero, else b5 | `msg[src] = 0` → (−1, []) |
| b5 if.then | retval := 0xFFFFFFFF; b31 | (−1, []) |
| b6 if.end | i := 0; b7 | `walk … ((en + 1) / 2).toNat src [] (−1)` |

**S1b's smoke lemmas do not serve S4** (read, not built): `d4`'s two continuations carry no fact about the byte, and `d3`'s carry
none about `p = end`, quantify len and dend away (`∀ r d`), and need k > 0 (`hpos : 0 < dest.addr + k`). DnClaim covers
space = 0 (SpaceOK: 0 ≤ space), where k = 0 and block 3 takes the no-probe arm. So S4 writes its own entry lemmas in S3's
fact-carrying CPS form: block 3 is `d15`'s shape (an `ite` on `0 + k = 0`, the probe after `k ≠ 0`), block 4 is `d16`'s
(the same `*p` test), block 5 is `d10`'s (retval := −1).

**What walk7 needs, and where each comes from:** `cap ≤ 254` and `cap ≤ Ld` (SP6's added premise) from the clamp k and SpaceOK
(Ld = space); `p < en` from `src ≤ en` and block 3's `src ≠ end`; `(en − 0 + 1) / 2 = n` at n = ((en + 1) / 2).toNat (0 ≤ en
from B1); `g = dnPut dest [] gd` (dnPut over the empty list is gd); len = −1 from T's 0xFFFFFFFF (`m1_eq`), i = 0 from T's
`0#32`; dest.addr = 0 = `[].length`; dend = k; the spec's walk equals `dnSpec` by unfolding it at `src ≠ en`, `msg[src] ≠ 0`
(`msgOf_getD`) and the clamp.

## The objects (to be written after this pin)
- **`tools/mk_dn_s4.py`** writes **`Brownfield/GreenDnJ4.lean`** (opened `'x'`) from a hand-written template, splicing ONE
  thing: `eDn_eq`'s right-hand side, tools/splice_entry_cv.py's stdout with the arguments above (refused unless rc 0 and one
  line; the placeholder refused unless found once). Contents: `slt254` (b0's signed read-back), `c254_eq` and `z0_eq` (T's
  constants as `ofInt`), `eDn_eq` (by `rfl` under `maxRecDepth 200000`, the W twin's form); the block lemmas `e0`–`e6` in CPS,
  one declaration each; `entry3` (block 3 at clamp k into walk7, for either k); **`dn_claim : DnClaim`**; and the closed
  witnesses `dn_witness_D1` and `dn_witness_D4` (the claim at S1b's stores D1 and D4, every hypothesis from S1b's `preD1` /
  `preD4`, beside the store's precondition and well-formedness).
- **`tools/mk_dn_s4_red.py`** writes **`attempts/GreenDnJ4Red.lean`** by SPLICE from the green file (S3's form): three
  one-change reds, each removing ONE fact at ONE use inside a proof. Its sites are pinned by an ADDENDUM to this file, committed
  before the red build.

## Predictions
| id | prediction |
|---|---|
| SQ1 | **`eDn_eq` holds by `rfl`** at `maxRecDepth 200000` (no other option on it), at the first build that reaches it. |
| SQ2 | **Where the stepper stops** (scored by the proofs elaborating as written, or by the error text): `vrunVJ` stops at the `ite` in b0 (the `slt` of 254 and space), at b3's first `ite` (`0 + k = 0`), at b3's `p = end` `ite` in both arms, and at b4's byte `ite`; it decides none of them. In b3's `k ≠ 0` arm it steps movechk's probe unaided from the context facts (0 ≤ k, k ≤ Ld, k ≠ 0). b1, b2, b5 and b6 run to their jumps. |
| SQ3 | **No new stepper rule and no file edited:** no file under `brownfield/` that exists at this pin is modified by S4 (`git diff --name-status --diff-filter=MDR <pin>^..HEAD -- brownfield/` lists none). |
| SQ4 | **GreenDnJ4 is green within 2 builds** (bf-960, bf-961 at most): at its green build `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 home paths in the log, and every `#print axioms` line within {propext, Classical.choice, Quot.sound}. |
| SQ5 | **`dn_claim`'s statement is S1b's `DnClaim` verbatim** (`theorem dn_claim : DnClaim`), so its hypotheses are exactly B1, SpaceOK, MsgLen and Bytes: no new ASSUMED, walk7's `cap ≤ 254` and `cap ≤ Ld` discharged inside. space = 0 is covered (b3's k = 0 arm). |
| SQ6 | **Exactly one `set_option` line** in GreenDnJ4 (`eDn_eq`'s `maxRecDepth 200000`); no heartbeat option. |
| SQ7 | **The witnesses** `dn_witness_D1` and `dn_witness_D4` are green at the same build, each by S1b's `preD1` / `preD4` with no new `decide`. |
| SQ8 | **The red file** regenerates byte-identical into an empty scratch directory (`cmp` 0), and its build gives exactly 3 errors, one at each site the ADDENDUM pins, each an `omega` failure, and no abort. |
| SQ9 | **S4 spends at most 4 logs** (at most 2 toward green, the red, one spare): within the price's 1–4. |

## What would show this plan wrong
- `vrunVJ` deciding b3's `0 + k = 0` test or b0's `slt` from a context fact (SQ2 FALSE; the `ite_cases` there would fail).
- The probe in b3's `k ≠ 0` arm needing a fact the context does not give (a stuck load): SQ2 FALSE, and b3 needs a hand step.
- `dn_claim` needing a hypothesis beyond DnClaim's (SQ5 is then FALSE by construction: the statement would not typecheck as
  `DnClaim`); the candidates are a bound on space beyond SpaceOK, or an order between src and end beyond B1.
- dest.addr's `0` not matching walk7's `[].length` by unification (one more `simp` at the call, not a new premise).

## ADDENDUM (the red sites, pinned after the green build bf-961 and BEFORE the red build bf-962)
`python3 -I tools/mk_dn_s4_red.py` wrote `attempts/GreenDnJ4Red.lean` (76 lines) from GreenDnJ4 as it stands green at bf-961,
and a second run into an empty scratch directory is byte-identical (`cmp` 0). It prints
`RED-LINES: e0_noRange:27 entry3_noNe:47 dn_claim_noClamp:72`. **SQ8 as pinned here:** the red build bf-962
(`PRIO=P1 ./logged-build.sh bf-962 attempts/GreenDnJ4Red.lean`, the audit arm) gives exactly 3 errors in both orders, one at
each of lines 27, 47 and 72, each an `omega` failure (the cleared fact is the only one that bounds its goal: space < 2^31 at
b0's read-back; src ≠ end at walk7's p < en; 254 < space at 254 ≤ Ld), and no abort.
