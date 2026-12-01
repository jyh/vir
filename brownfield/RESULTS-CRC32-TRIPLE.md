# STATUS-vir row 555: crc32_z_V1's memory-safety triple at L2 — results against PREDICTIONS-CRC32-TRIPLE (bb63684)

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`. The order of commits:
- predictions, with T's term TL_crc32_v1.lean (bb63684);
- the probe attempts/Crc32Probe.lean (bd9a890), then bf-180;
- the first cut (1937c61), then bf-181 red;
- the spliced entry (98a36c3), then bf-182 GREEN;
- the reds pinned (1b81218), then bf-183 and bf-184 (2227f0e).

## The result
`Brownfield.CR.crc32_v1_safe` is **GREEN** (bf-182, `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`,
`[propext, Classical.choice, Quot.sound]`). **zlib's crc32_z, in zlib's configuration without W and with its table passed as a
parameter, is memory-safe at L2 over T's term.** Given buf's region of at least len's size_t reading of cells and the table's 256
cells, no run faults and both regions are unchanged. There is no hypothesis on any cell's value.

## Scores
| id | measured | verdict |
|---|---|---|
| CS1 | The claim as pinned: it closes on hlen alone, with no cell-value hypothesis, on the three axioms (bf-182 :155). | **HOLDS** |
| CS2 | GreenAdler's shape. There is one lemma per reachable block entry: c9 (return), c8, c6/7 (the tail, by induction on len's toNat), c3/4/5 (the unrolled loop, by strong induction, 8 a trip, via `toNat_sub64`) and c0/2. Block 1 (the null branch) is never entered: T folded the null test to false (buf is a capability). The VALUE slots (crc, crc.addr, retval) are universally quantified. The invariant is o + la = len0 with 0 ≤ o and len0 ≤ Lb. | **HOLDS** |
| CS3 | **One new lemma, `and255`** (the mask bound, stated as ldR's side condition `0 ≤ 0 + toInt (x & 255) ∧ … < 256`), and no round lemma. It is applied by a LOCAL stepper step (`vstepC`/`vrunC`: `first \| vstep \| refine ldR rfl (and255 _) ?_`), defined in GreenCrc32.lean. **0 library lines:** `git diff bb63684 HEAD` over Stepper, StepperV, Green and GreenAdler is empty. The only library file added is GreenCrc32.lean. | **HOLDS** (the local macro disclosed: a tactic, not a lemma) |
| CS4 | **155 lines ≤ 320. 5 builds ≤ 8,** each `ticket P2` on committed sources: the probe bf-180, the red bf-181, the green bf-182, and the reds bf-183 and bf-184. | **HOLDS** |
| CS5 | **A** (the table 255 cells in PostC :36 and TC :40): bf-183 gives **THREE errors at :99, :117 and :149**, as pinned. At :99 and :117, jC's `rfl` meets a goal that is not a jump: `vrunC` stopped at a table load, which is the semantic stop. :149 is the statement mismatch. **B** (hlen `≤ Lb + 1`, :145): bf-184 gives **ONE error at :149**, `omega could not prove the goal` (c0's hL), as pinned. | **HOLDS** |

**Row 555 whole: 5 of 5 predictions HOLD**, with one file of 155 lines and 5 builds (one probe, one red).

## The probe and the red, disclosed
- **bf-180, the probe (not a verdict):** block 7 stepped by `vrun` stops at the table load. Its index is
  `(Bin.and.ap (Bin.xor.ap ca (setWidth 64 (ofInt 8 (fb (b + o))))) 255#64).toInt`, which the stepper's `omega` cannot bound. That
  is what fixed and255's statement.
- **bf-181, red:** a parse error at :140. eCrcV1_eq's right-hand side had been TYPED from splice_entry.py's output with one `)`
  missing, which is the failure the splice tools exist to prevent. It was replaced by the tool's own output, by script (the line now
  equals the output byte for byte). Every other declaration elaborated in bf-181, c3 included.
- bf-181's log carried a LEAN_PATH trace with a home path. It was redacted to `~/fleet` before its commit, and the gated commit
  refused it until then.

## What this does NOT claim
- The `--movechk` term (855,962 B, T row 558): no pointer-formation probe is checked here.
- The VALUE (row 556), or the ORIGINAL file with its global table (row 557's T change).
