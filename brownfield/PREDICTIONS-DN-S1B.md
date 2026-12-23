# PREDICTIONS-DN-S1B — STATUS-vir row 843, S1b: the STATEMENT LAYER of musl v1.1.2's `__dn_expand` over its hardened term (pinned before its build)

Written 2026-12-06 by the 209th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**
S1b is the second half of PRICE-MUSL-DN-0B's stage S1 (2–4 logs; S1a used 2). It is the state skeleton read from T's layout,
the precondition (B1 stated), the postcondition in S1a's spec, closed examples, and the measurement of what each of T's four musl
rules (B1–B4, rows 836–837) adds to the typing.

**B1's ASSUMED contract binds every statement:** `end` and `src` are offsets into base's region, 0 ≤ src ≤ end ≤ its length.

## Measured before the pin (no Lean)
**T's layout of `dn_v2_j`.** It has 16 slots after the tag:
- the i32 parameter `space`;
- 5 i32 slots: retval, space.addr, len, i, j;
- 5 Int offsets: end.addr, src.addr, p, dend, dest.addr;
- 2 caps: base, dest;
- B3's phi `cond` (i32);
- B1's two Int offsets `end` and `src` (class `poff`).

The chain has 31 tested blocks (`splitN 62`). The default returns retval. base is never stored; dest is stored. B4's one live
load is dest.addr, re-read in cond.end.

**What B1–B4 add to the typing.** The tool is `tools/dn_typing_adds.py`, new. Its output is object-MUSL/dn-typing-843.out.
- **The method.** Every node of each term is typed from T's AST, and keyed by its form: the op with its widths, and the operand
  types. The forms of v1.1.2's term are compared with the union over the 15 hardened terms whose S2B typed lift is proved. Each
  of those 15 terms is mapped to its Typed module by import lines.
- **B1** adds 2 Int state components (end, src). They are read only in the entry block (6 copies into end.addr, src.addr and
  p). B1 adds 0 new forms; every later use of the offsets is an ordinary `off` slot, as in strlcpy.
- **B2** adds 3 sites of `prim eq` on two non-constant Ints: two in cond.end, one in if.then6. The form already occurs in the
  proved terms (with a constant operand). The signature has no site in any of the 15. B2 adds 0 new forms.
- **B3** adds 1 component, `phi cond : bits32`. It is the first phi of a non-Bool type in the 16 terms. Its type, bits32, is
  already a component type. B3 adds 0 new forms.
- **B4** adds nothing: one slot re-read, which is a projection like every other slot read.
- **3 forms are new to all 15 proved typed lifts, and none is at a B-rule site.** All three are musl's own C:
  - `cmp slt 64`, in for.cond (the counter's guard `i < end - base`) and in lor.lhs.false44;
  - `cmp sle 64`, in if.end24 and if.then36;
  - the checked `shl 32`, in if.end11 (the pointer's offset, `(p[0] & 0x3f) << 8`).

  **FINDING for S3's price:** vstepV's branch simp set names `BitVec.ult` and `BitVec.ule`, not `slt` or `sle`. A symbolic
  signed guard may need its own step, and the checked shift its own overflow fact. b11 is already FLAGGED.
- **The tool can fail.** `--selftest` passes 4 of 4: a plant at a new width reads NEW; a plant of a known op at new operand types
  reads NEW; B2 counts eq(slot, slot) and never eq(slot, 0); the control, the proved terms against themselves, reads 0 NEW.
  `--mutant untyped` (operand types dropped from the key) reds exactly arm S2.
- **LIMITS**, printed with the verdict: a form is T's Python AST, not Lean's typed term. An equal form is an equal shape of
  obligation, not a ported derivation.

**D4, chosen by a rule.** The census has 26 cases whose output writes a byte ≥ 128; D1–D3 write none. D4 is the first case in
census order with space ≥ 1 whose output returns a length and writes a cell ≥ 128: P092.
- The message is `[3, 192, 5, 1, 1, 128, 0, 5, 192, 5, 5]`, with src 4 and space 2.
- The spec writes [128, 0] and returns 3.
- T's interpreter, from D4's store, is DONE at step 600 returning 3.

**The claim's message bound.** The counter i is a CHECKED i32 that steps by 2 while i < end. With end near 2^31, a pointer to
itself overflows it and the term faults, so a claim with no bound on end is false. The claim takes DNS's own limit, end ≤ 65,535.

## The objects
- **`tools/mk_dn_s1b.py`** (new): the generator. It refuses on any shape it does not expect:
  - unless T regenerates the TL file;
  - unless the caps are exactly base then dest, with base never stored;
  - unless blocks 3 and 4 have the jumps, memory ops and probes the lemmas assume;
  - unless block 3 opens with `sext 32 64` of the phi, then `toIntS 64`, then a test;
  - unless the default returns retval;
  - unless B4's live loads are exactly dest.addr in cond.end;
  - unless T on D4 is DONE with the mirror's return value.

  It prints the red file's expected error lines, `RED-LINES: d3_noLd:30 d4_noByte:41 d4_noBound:52 postD1_red:61`.
- **`Brownfield/GreenDnJ.lean`** (generated; 270 lines, 21,327 B; namespace Brownfield.DNV):
  - the skeleton: `DlDn`, `FatDn`, `dn_chain` and the length example, `dRetDn` (spliced) and `dn_default`, `FatDn_subst`,
    `sDn`, `TDn`, `goDn`, `goRDn`, `jDn`;
  - the statement: `B1`, `SpaceOK` (dest exactly `space` cells, an i32 ≥ 0), `MsgLen` (end ≤ 65,535), `Bytes`,
    `bytes_of_nat`, `msgOf` (base's first `end` cells), `dnPut`, `PostDn` (the result is the spec's value as an i32; base
    unchanged; dest holding the spec's cells over its old contents);
  - **`DnClaim`**, the claim S2–S4 prove, stated and not proved: `Triple (RegionAt base Lb fb ∗ RegionAt dest Ld gd)
    (DNR.eD (DNJ.e_v2 en src space) base dest) (PostDn … (DNS.dnSpec (msgOf base fb en) en src space))`;
  - the smoke lemmas, in CPS under `vrunVJ`:
    - `d31`: the return into PostDn;
    - `d4`: B1's shared cap, base's cell p and its poison join;
    - `d3`: B3's phi, widened by hand as sum_copy does (`mopR` with `sext32_64`, `toIntS64`); B4's re-read of dest.addr;
      movechk's probe of dest's cell; B2's equality p = end;
  - at each of D1, D2, D3 and D4:
    - `pre`: the store meets DnClaim's precondition, the two regions and WF from L2's op triples, B1, SpaceOK, MsgLen, Bytes;
    - `run`: the term's IR run from that store ends with exactly S1a's `dnOut`, the return value and every dest cell, by
      `decide +kernel`;
    - `post`: the post's contents at that store read as `dnOut`;
  - `storeD2` and `storeD4`;
  - 17 `#print axioms` lines.
- **`attempts/GreenDnJRed.lean`** (generated, 63 lines). Each declaration is a GreenDnJ text with one change:
  - `d3_noLd`: without dest's bound;
  - `d4_noByte`: without the byte fact;
  - `d4_noBound`: without p's bound;
  - `postD1_red`: D1's post link with dest claimed unwritten (`dnPut` of `[]`).
- `open_census.py --dry` over both files: 0 findings (45 and 4 declarations).

## Predictions
| id | prediction |
|---|---|
| SB1 | Both generated files equal a fresh regeneration into an empty scratch directory (`cmp` 0 each), at the pin and at scoring. |
| SB2 | bf-950, `PRIO=P1 ./logged-build.sh bf-950 Brownfield.GreenDnJ`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 home paths. Each of the 17 `#print axioms` lines names only axioms from {propext, Classical.choice, Quot.sound}. |
| SB3 | `dn_chain`, the length example, `dn_default` and `FatDn_subst` elaborate by `rfl` with no `set_option`. If not, the failure is a RESOURCE limit at those declarations, fixed by an option there, never by a changed statement. |
| SB4 | **The term against the spec at four stores.** `runD1`–`runD4` hold. At D4 this means the term stores the byte 128 as 128 (an unsigned read of the i8), as the native binary does. |
| SB5 | **The statement is not vacuous.** `preD1`–`preD4` hold: each store meets DnClaim's precondition. `postD1`–`postD4` hold: at each store, the post's contents read exactly as `dnOut`. With SB4, DnClaim's conclusion is true of the term's actual run at four stores. |
| SB6 | **The stepper meets every B rule with no new rule.** `d31`, `d4` and `d3` are green under `vrunVJ`, with only the two hand `mopR` steps in d3. |
| SB7 | **The control.** bf-951, `PRIO=P1 ./logged-build.sh bf-951 attempts/GreenDnJRed.lean`, ends with `saltbuild EXIT=1` and has exactly 4 errors in both orders, at lines 30, 41, 52 and 61 (RED-LINES). There is no abort. |
| SB7a | The three smoke reds each fail at their `refine ite_cases` line, because the stepper stops at the step whose fact was removed: dest's probe load, the poison join's test, and base's load. |
| SB7b | `postD1_red` fails as ``Tactic `decide` proved that the proposition … is false``. |
| SB8 | 2 logs (bf-950, bf-951). S1 then totals 4, the top of its priced 2–4. |
| SB9 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files: the pin adds its files and modifies none. |

## What would show the design wrong
- **A `run` fact false.** The term's run would then differ from the native binary at a store where T's interpreter and the
  native binary agree. That is a finding about the lifted term, recorded as such. It may surface as an ABORT rather than an
  error (a seat card); it is then re-driven cell by cell with small decides.
- **A smoke lemma that needs a new stepping rule.** The B rules would then add to the proof, not only to the statement. It is
  priced into S2 or S3.
- **A smoke red that is green.** The removed fact would then not be on the path the lemma steps.
- **A green build that needed a changed statement.**
