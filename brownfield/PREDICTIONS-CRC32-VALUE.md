# STATUS-vir row 556: crc32_z_V1's VALUE at L2 — predictions, pinned BEFORE any value Lean

Written 2026-12-01 by the 124th vir head on local branch `brownfield-layer`, after row 555 (RESULTS-CRC32-TRIPLE b097e8b).
**When this file is committed:**
- no crc32 value Lean exists: no spec file, no table file, no value proof, no probe for it; no build has run for this row;
- the term is row 555's, `Brownfield/TL_crc32_v1.lean` (T at a41be8e, the non-movechk layer term, 16,632 B, 10 blocks), and its
  safety proof is `Brownfield/GreenCrc32.lean` (`CR.crc32_v1_safe`, bf-182);
- the numbers below come from one scratch run of the reference (`ref` in tools/crc32_interp_check.py, re-stated) over the table
  read from crc32.h.upstream :5-57: poly = crc_table[128] = 0xedb88320; crc_table[j] = 8 bitwise rounds of j for all 256 j;
  ref(0, "123456789") = 0xcbf43926; ref(0, [0]) = 0xd202ef8d; the zero-table run on (0, [0]) = 0xff000000.

## The objects
- **The spec** (Brownfield/CrcSpec.lean): from the C's own reference and the CRC catalogue, not from T's term. `crcBit c` is one
  reflected step (`c >>> 1`, XOR 0xedb88320 when c's low bit is set); `crc8` is 8 of them; `crcRun c f p n` folds the n cells from
  p, one byte at a time, as `crc8 (c ^^^ byte)`, the byte being the cell's low 8 bits as a `const unsigned char` load reads it;
  `crc32Val crc f p n = crcRun ((~~~crc) &&& 0xffffffff) f p n ^^^ 0xffffffff` at 64 bits (uLong), the C's pre- and
  post-conditioning.
- **The table** (Brownfield/Crc32Table.lean): `zTab : List Nat`, GENERATED from crc32.h.upstream :5-57 by
  tools/gen_crc32_table.py, never typed. The precondition: `∀ j < 256, ft (t + j) = zTab[j]`.

## Predictions
| id | prediction |
|---|---|
| CV1 | **The claim:** `crc32_v1_value (crc len b t : Int) (Lb : Nat) (fb ft : Int → Int) (hlen : (BitVec.ofInt 64 len).toNat ≤ Lb) (htab : ∀ j : Nat, j < 256 → ft (t + j) = (zTab.getD j 0 : Int)) : Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (eCrcV1 crc b len t) (PostCV b t Lb fb ft (crc32Val crc fb b (BitVec.ofInt 64 len).toNat))`, where PostCV says the result is that value and both regions are unchanged. It closes on hlen and htab alone, with no hypothesis on buf's cells or on crc, on the three axioms. |
| CV2 | **The spec reproduces the catalogue:** `crc32Val 0` over the cells "123456789" is 0xcbf43926, and over one cell 0 is 0xd202ef8d, each by kernel evaluation in Lean. |
| CV3 | **The table lemma:** for every j : Fin 256, entry j of zTab, read as T reads a table cell (an i32, zero-extended to 64), equals `crc8 j`. ONE `decide +kernel` over Fin 256 decides all 256 entries. |
| CV4 | **The round lemma:** for all 64-bit c and every d < 256, `(c >>> 8) ^^^ crc8 ((c ^^^ d) &&& 0xff) = crc8 (c ^^^ d)`. It is proved from crcBit's XOR-linearity with **no `bv_decide`** (whose SAT path adds a native axiom), so `#print axioms` on it reads within the three. With CV3 it turns T's table step into the spec's byte step. |
| CV5 | **The structure (GreenCrc32's, with values):** one lemma per block entry. The invariant at both loops is: the crc slot (crc.addr's) = `crcRun c0 fb b j`, buf's offset = j, j + len slot = len0 ≤ Lb. The 8-round block (while.body) gets its OWN lemma, entered with a continuation (the heartbeats card). Each table load is stepped by a local step (`vstepV` plus `ldR` with and255, as vrunC). **No value branch:** no `ite_cases` anywhere (the only tests are on len). |
| CV6 | **0 library lines:** Stepper, StepperV, GreenCrc32 and every other Green*/Refute* file are unchanged; the new Lean is CrcSpec, Crc32Table (generated), GreenCrc32V and RefuteCrc32V, plus attempts/. No `set_option` in the spec or the value proof. |
| CV7 | **≤ 450 hand-written lines** (CrcSpec + GreenCrc32V + RefuteCrc32V; the generated table not counted) and **≤ 14 builds** (probes and reds included), each `ticket P2` on committed sources. |
| CV8 | **The reds:** (a) zTab with entry 1 XORed with 1 (row 553's control entry) reds the table lemma and ONLY it: ONE error, at CV3's line. (b) **Without htab the claim is FALSE**, by TLRefute's route on RefuteUnesc's two-region store `wst [0] 256` (buf one cell 0 at cap 0, the table 256 cells of 0 at cap 1): T's S1 run of `tl_crc32_v1 0 0 1 1` finishes with 0xff000000 (kernel evaluation), so no triple gives the spec's 0xd202ef8d; and the value claim's statement with htab dropped is refuted against that store. The control: the spec's value at that input is 0xd202ef8d (CV2), and under htab the green instance gives it. |

**What would show this file wrong:** another hypothesis in the claim; a `bv_decide` or any axiom beyond the three on a green
lemma; a value-dependent split; a library line; a table entry typed by hand; a row edited after the Lean is committed.
