# STATUS-vir row 520: the price of discharging u32_add_x86_proved's target-side premises for ONE concrete layout — a design note, before any proof

Written 2026-12-01 by the 113th vir head on local branch `brownfield-layer`. Nothing here is proved. The estimates are INFORMED by
this branch's measured pace (2–4 bf builds per item, rows 513–518). They are not measured for these premises.

## What is read (from the tree)
- No theorem in the tree discharges a target-side premise for a concrete program. k7's router x86 theorem keeps them all as
  hypotheses too (k7/K7/RouterProved.lean).
- `u32_add_x86_proved'` (X86Live.lean) keeps 12 such premises.
  - Definitional, by choosing the terms: `hCdef`, `hP` and `hstub`.
  - Choices plus computation: `hC` (an `ilen`), `hb` (code bytes < 2^64), `hNm` and `hNt` (buffer needs), `hL` (`Lay3.Ok`: 17
    no-wrap and disjointness facts, s3/S3/Rel3.lean:38), `hcanon` (every code address canonical) and `hretc`.
  - The CALLER's state: `hD` (`DriverCall`: the registers, return address, ENV words and memory representation at entry,
    s3/S3/Place3.lean:210) and `hrip`.

## The design (DEFAULTS)
- **`hD` and `hrip` stay hypotheses.** They are the calling contract: what any caller must establish. Discharging them means fixing
  a concrete initial CPU state, which says less, not more.
- **One concrete `Lay3`** with constant addresses, ENV, stack, BUF and CB in disjoint ranges below 2^47. `hL` is then a conjunction
  of `omega` facts over `toNat`.
- **`ilen` is the real encoder's length function** if x86lean exports one. If not, a constant such as 15, and the RESULTS then say
  that the byte layout is padded.
- **`hb`, `hNm`, `hNt`** by kernel evaluation of `lower2T`, `lower3u` and `S3.bytes` on the concrete program. This is the main
  unknown: no measurement exists of `decide` or `rfl` over S3's lowering of a dispatcher.
- **`hcanon`** from one general lemma (an address below 2^47 is canonical) and the code's byte bound.

## Price
| premise | means | estimate |
|---|---|---|
| hCdef, hP, hstub | the choice itself (`rfl`) | ~0 builds |
| hretc | `decide` on a constant | ~0 |
| hC | the ilen choice (and a lemma if the encoder's) | 0–1 |
| hL | 17 facts by `omega` on a concrete Lay3 | 1–3 |
| hcanon | one general lemma + the byte bound | 1–3 |
| hb, hNm, hNt | kernel evaluation over the lowered code | 1–4, **unmeasured risk** (a deep-recursion wall, as the TL-GREEN symbolic one, is possible) |
| **total** | | **3–11 bf builds, about 0.2–0.6 seat-days at this branch's pace** |

**Default:** take it for u32_add as O111's next act after the open reads, at P2 beside O95, never ahead. Measure the kernel cost of
`hb`/`hNm` FIRST, with a red-first probe, because that is the only unmeasured line. **What would show this note wrong:** a premise
outside this inventory, or `hb`'s evaluation failing to close in a bounded build.
