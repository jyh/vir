# PREDICTIONS-DN-S3 — STATUS-vir row 845, S3: musl v1.1.2's OUTER WALK over its hardened term (pinned before its first build)

Written 2026-12-06 by the 211th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects,
the probe included.** S3 is PRICE-MUSL-DN-0B's stage S3, priced at 4–10 logs.

**B1's ASSUMED contract binds every statement:** `end` and `src` are offsets into base's region, 0 ≤ src ≤ end ≤ its length.

## Measured before the pin (no Lean)
**The blocks, printed by T** (`tools/block_tree.py dn_v2_j 0 … 20 24 … 31`; CP1 identical to the registered TL file, 32 blocks).
Slots (sDn): x.1 space, x.2 retval, x.3 space.addr, x.4 len, x.5 i, x.6 j, x.7 end.addr, x.8 src.addr, x.9 p, x.10 dend,
x.11 dest.addr, x.12 base's cap, x.13 dest's cap. Each outer block, mapped to the spec's `DNS.walk` clause:

| block | T's text (abridged) | `walk` clause |
|---|---|---|
| b7 for.cond | `sext 32→64 i`, `ofInt 64 (end − 0)`, `cmp slt 64`; b8, else b30 | fuel: `n + 1` (i < end) vs `0` |
| b30 for.end | retval := −1; b31 | `walk 0 = (−1, out)` |
| b8 for.body | base's cell p + poison join, `ofInt 8`, `zext 8→32`, `and 192`, `cmp eq 32 … 0`; b9 if nonzero, else b16 | `b &&& 0xC0 ≠ 0` |
| b9 if.then6 | `p + 1 = end` (Int eq); b10, else b11 | `p + 1 = en` |
| b10 if.then10 | retval := −1; b31 | `(−1, out)` |
| b11 if.end11 (FLAGGED) | cells p and p + 1 (two poison joins), `and 63`, **`chk shl 32 … 8`**, `zext`, `or`; j := or; `cmp slt 32 len 0`; b12, else b13 | `j := ((b &&& 63) <<< 8) ||| p[1]` |
| b12 if.then18 | len := `trunc 64→32 (ofInt 64 (p + 2 − src))`; b13 | `ln' := p + 2 − src` (ln < 0) |
| b13 if.end24 | `sext j`, `ofInt 64 (end − 0)`, `cmp sle 64 end j`; b14, else b15 | `j ≥ en` |
| b14 if.then31 | retval := −1; b31 | `(−1, out)` |
| b15 if.end32 | p := `0 + toIntS 64 (sext j)`; movechk probe of base's cell p − 1 unless p = 0; b28 | `walk … n j out ln'` (via b28, b29) |
| b16 if.else | base's cell p + poison join, `ofInt 8`, `cmp eq 8 … 0`; b17 if nonzero, else b24 | `b ≠ 0` |
| b17 if.then36 | base's cell p again, `zext`, **`chk addNsw 32 … 1`**, `sext`, `ofInt 64 (end − p)`, `cmp sle 64`; j := add; b19, else b18 | `b + 1 ≥ en − p` |
| b18 lor.lhs.false44 | `sext j`, `ofInt 64 (dend − dest.addr)`, `cmp slt 64`; b19, else b20 | `b + 1 > cap − out.length` |
| b19 if.then51 | retval := −1; b31 | `(−1, out)` |
| b20 if.end52 | b21 (S2's `d21`: the copy, then b27) | the label copy and its '.'/0 |
| b24 if.else61 | `cmp slt 32 len 0`; b25, else b26 | the zero byte: `if ln < 0` |
| b25 if.then64 | len := `trunc 64→32 (ofInt 64 (p + 1 − src))`; b26 | `p + 1 − src` |
| b26 if.end70 | retval := len; b31 | `(ln, out)` |
| b27, b28 | jumps (b27 → b28 → b29) | — |
| b29 for.inc | i := **`chk addNsw 32 i 2`**; b7 | the fuel's `n` |

**The new stepping needs, named before any proof:**
1. **Four signed 64-bit guards** (b7 slt, b13 sle, b17 sle, b18 slt) and **two signed 32-bit ones** (b11 and b24, `len slt 0`).
   S1b's FINDING stands: `vstepV`'s branch simp names `BitVec.ult`/`ule` only. The plan does NOT add a stepper rule: the
   stepper runs to each block's `ite`, `ite_cases` splits it, and a read-back lemma turns the stepped Boolean into the Int fact
   (`sext (ofInt 32 a)` is `ofInt 64 a` on the i32 range; `slt`/`sle` on `ofInt 64` values in range are `<`/`≤`).
2. **The checked `shl 32` needs NO overflow fact** (a correction to row 845's text "its overflow fact from p[0] & 0x3f ≤ 63"):
   `Chk.ap .shl a b` (l2/VIRL2/ModInt.lean:89) faults only when the shift amount b.toNat ≥ 32, and b is the constant 8. The
   VALUE still needs a read-back (`(x &&& 63) <<< 8 ||| y` on bytes is the spec's Nat j, < 16384).
3. **Two checked adds**: b17's `zext b + 1` and b29's `i + 2`, each one hand `mopR` (as d21's decrement). The counter's range
   comes from MsgLen: i < end ≤ 65,535, so i + 2 fits.
4. **The fuel**: the walk runs `(en + 1) / 2` iterations; at block 7 with counter i, the fuel is `(en − i + 1) / 2`.
5. **S2's `d21` premises**: P < Lb (P = p + b + 1 < en ≤ Lb, from b17's room check) and D ≤ Ld (D = d + b + 1 ≤ cap ≤ Ld, from
   b18's). Its J is b17's sum, `ofInt 32 (b + 1)`.

**The planner** (`object-MUSL/price-839-dn_v2_j.out`, weighted_planner, θ 200,000): of the outer blocks only b11 is FLAGGED
(WALKED 216,284; decl ≥ 2). Its LIMIT: the weights are vstepRSN's (stage 3 safety), and the J value stepper is unprofiled;
S2's two FLAGGED blocks (b22 233,503, b23 240,132) each built as ONE declaration in a 3.6 s file (bf-953). So the plan cuts by
block, one declaration per stepped block, and does not split b11.

## The objects (to be written; the pin holds only the probe)
- **`Brownfield/DnS3Probe.lean`** (in this pin, hand-written): 13 `example`s, one per stepped outer block (7, 8, 9, 11, 12, 13,
  15, 16, 17, 18, 24, 25, 29), each `goDn t` then `vrunVJ FatDn_subst`, `trace_state`, `all_goals sorry`, with the slot forms the
  lemmas will use (len and i as `ofInt 32`; end, src, p, dend, dest.addr as offsets; j as `ofInt 32 jn` where b11 or b17 set it)
  and the byte facts a load's poison join needs. Not a result.
- **`Brownfield/GreenDnJ3.lean`** (after the probe; hand-written): read-back helpers (the signed guards, b8's `and 192`
  test over the 256 bytes, b16's `eq 8`, the pointer offset's value, `trunc 64→32`, the two checked adds), `msgOf`'s cell
  lemma, `dnCells` against the spec's `List.range` map; the block lemmas `d7`–`d30` in CPS, one declaration per block; and
  **`walk7`**, row 845's lemma, by induction on the fuel n:
  > for every n, i, p, ln, out, retval, j and g: if (en − i + 1) / 2 = n, 0 ≤ i ≤ en + 1, 0 ≤ p < en, |out| ≤ cap, −1 ≤ ln ≤ en + 1,
  > (ln < 0 → src ≤ p), g = dnPut dest out gd and `DNS.walk (msgOf base fb en) en src cap n p out ln = o`, then
  > `TDn … o 7` holds with len = ofInt 32 ln, i = ofInt 32 i, p, dest.addr = |out|, dend = cap and dest holding g,
  under `Bytes base Lb fb`, en ≤ Lb, MsgLen (en ≤ 65,535), 0 ≤ src and cap ≤ Ld. CPS-free: every exit reaches `d31`.
- **`attempts/GreenDnJ3Red.lean`**, generated by **`tools/mk_dn_s3_red.py`** (S2's splice form, refusing unless each replaced
  text occurs the stated number of times): three one-change reds, each removing ONE fact at ONE use inside a proof (never a
  statement change, which would red its dependents too: a seat card). Their sites are pinned by an ADDENDUM to
  this file, committed before the red build.

## Predictions
| id | prediction |
|---|---|
| SP1 | **The probe** bf-955, `PRIO=P1 ./logged-build.sh bf-955 Brownfield.DnS3Probe`: `saltbuild EXIT=0`, 0 errors in both orders, and exactly 13 `declaration uses 'sorry'` warnings (one per example). |
| SP2 | **Where the stepper stops** (read from the probe's goals): `vrunVJ` stops at the block's last `ite` in b7, b8, b9, b11, b13, b15, b16, b18 and b24 (it decides none of those tests, no context fact naming them); it stops at the `chk addNsw` in b17 and b29; it runs to the JUMP in b12 and b25 (`ofInt 64` and `trunc` step by `rfl`). **b11's `chk shl` is stepped by `vrunVJ` with no stop** (need 2 above). |
| SP3 | **No new stepper rule.** No file under `Brownfield/` that exists at this pin is modified by S3 (`git diff --diff-filter=MDR <pin>^..HEAD -- brownfield/` lists none); the signed guards are handled by `ite_cases` plus read-back lemmas in GreenDnJ3. |
| SP4 | **GreenDnJ3 is green within 3 builds after the probe** (bf-956 … bf-958 at most): at its green build `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 home paths in the log, and every `#print axioms` line within {propext, Classical.choice, Quot.sound}. |
| SP5 | **No heartbeat or recursion option**: GreenDnJ3 sets neither `maxHeartbeats` nor `maxRecDepth`, and b11's lemma is ONE declaration (the planner's FLAGGED is not binding for the J value stepper). |
| SP6 | **`walk7`'s hypotheses are those listed above**, nothing more: no new ASSUMED beyond B1, and no hypothesis on the message's contents beyond `Bytes`. |
| SP7 | **The red file** regenerates byte-identical into an empty scratch directory (`cmp` 0), and its build gives exactly 3 errors, one at each site the ADDENDUM pins, and no abort. |
| SP8 | **S3 spends at most 6 logs** (probe, at most 3 toward green, the red, one spare): within the price's 4–10. |

## What would show this plan wrong
- The stepper deciding a signed guard in the probe (then SP2 is FALSE and the read-back lemma there is not needed).
- A block needing a split into two declarations (b11 is the candidate): SP5 FALSE.
- The walk needing a hypothesis beyond the listed invariant (e.g. a parity fact on i, or a bound on cap): SP6 FALSE.

## ADDENDUM (the red sites, pinned after the green build bf-958 and BEFORE the red build bf-959)
`python3 -I tools/mk_dn_s3_red.py` wrote `attempts/GreenDnJ3Red.lean` (165 lines) from GreenDnJ3 as it stands green at bf-958,
and a second run into an empty scratch directory is byte-identical (`cmp` 0). It prints
`RED-LINES: d29_noRange:24 d17_noByte:40 walk7_noRoom:131`. **SP7 as pinned here:** the red build bf-959
(`PRIO=P1 ./logged-build.sh bf-959 attempts/GreenDnJ3Red.lean`, the audit arm) gives exactly 3 errors in both orders, one at
each of lines 24, 40 and 131, each an `omega` failure (the cleared fact is the only one that bounds its goal: i + 2 < 2^31;
the byte's ≤ 255; D ≤ Ld), and no abort.
