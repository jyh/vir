# PREDICTIONS — the router's theorem at the addresses S4 uses

Pinned 2026-12-19, off db76248d (the branch of S4 for the router), before any line of `RouterAt.lean` is written or elaborated.

**Why.** `RESULTS-S4-ROUTER.md` has this limit: *no Lean theorem is instantiated at the addresses used here: that its layout premises
hold for them is read, not proved.* This row removes it. It also says, as theorems, what the first column of the test's table means:
where the Lean oracle says DONE or FAULT, the machine model must return that status. Nothing proved is edited, and no file of `k7/`
changes. The new file is `s4/RouterAt.lean`, elaborated in the `k7/` project by `emit.sh`, as `RouterOracle.lean` is.

## What was known when this was pinned
The statements of `K7.compile_x86_noovf`, `K7.router_x86_tied`, `K7.router_triple_x86_proved_tied_p`, `S3.compile_refines_mem_R`,
`S3.resWhy_false`, and the closed instance of `k7/probes/RouterWitP.lean`, all read in their sources. The layout there is another one:
code at 0x400000, the region below ENV, every instruction 15 bytes long. Nothing of this row was tried.

## The layout, `layS`
It is the start state of `run_router.c`, with the two rooms as variables, in bytes.

| field | value |
|---|---|
| code base | 0x200000000000 |
| `envTop`, `env0` | 0x200100010000, 0x20010000fff0 |
| `envLo` | `env0` − er |
| `rsp0` | 0x20011000fff8 |
| `stkLo` | `rsp0` − sr |
| `buf`, `bufN` | 0x200120000000, 64 words |
| `cb` | 0x200130000000 |
| region | 87 cells at 0x200200000000, so the capability is p = 4399120252928 |
| `ret0` | any canonical address |
| `stubRet` | `base` + the size of the stub's head |

**The instruction lengths are a variable too:** any function `ilen` from operations to 1 … 15. An x86-64 instruction is at most 15 bytes
long, so the theorem covers the assembler's lengths, whatever they are.

## The theorems
C is `ctxOf ilen T main base` (checked) or `ctxOfU ilen T main base` (unchecked), and P the program of the same name. The world σ is any
store whose one region is 87 cells at p, well-formed, with every cell in the signed 64-bit range. The rooms satisfy 280 ≤ er ≤ 65520 and
48 ≤ sr ≤ 65528. The machine s is any one in `DriverCall` on that layout, with `rip` = base.

- **`layS_ok`**: the layout premise `Lay3.Ok`.
- **`start_exists`**: for every such σ, er, sr and `ret0`, a machine in `DriverCall` with `rip` = base exists.
- **`router_at`** (checked):
  1. If the source run finishes in σ', then for some number of steps the machine has returned DONE and the word at 0x200200000000 + 8 i
     is cell p + i of σ', for every i < 87; or it has returned OVF.
  2. If the source run faults, the machine returns FAULT or OVF.
  3. If no step of the source run leaves the signed range (`SrcInRange`), neither case has the OVF alternative.

  RES is in none of them.
- **`want_done`, `want_fault`** (checked): the same, said of the oracle. `world` and `iter` are `RouterOracle.lean`'s definitions, copied.
  For every array of 87 in-range cells: if the checked source run from that world, at any fuel, ends in `ret` of the capability, then the
  machine returns DONE with that run's 87 cells. If it stops in range, not at a `ret`, with no step, then the machine returns FAULT.
- **`want_done_u`** (unchecked): as `want_done`, with sender and topic in [0, 4).
- **Closed instances**, every premise discharged: one world that ends DONE and one that ends FAULT (checked), one DONE (unchecked), each at
  the lengths "15 for every instruction" and the full room.

**Not claimed.** At FAULT and OVF nothing is said of the memory, though the test compares all 87 cells there. An expected OVF is not shown
to be a machine OVF: `router_at` gives DONE or OVF there. That `DriverCall` describes the registers and memory the C file sets up is read.

## Predictions
- **AT1.** `RouterAt.lean` elaborates with `saltbuild EXIT=0`. Every theorem above depends on no axiom outside propext, Classical.choice
  and Quot.sound.
- **AT2.** The kernel evaluates the two instruction counts with `ilen` a free variable: 731 and 651, RF1's figures. So the count is a
  theorem for every assignment of lengths. If it does not evaluate, the fallback is the fixed table of lengths, and AT2 is FALSE.
- **AT3.** No premise is added to the statements above, and no bound is moved.
- **AT4.** An `#eval` in the same file reads the test's worlds and the length table. 1,165 of 1,165 worlds have 87 cells, all in range,
  and every length is in 1 … 15 (1 … 8). So, of the 1,165 worlds: `want_done` covers the 940 expected DONE, `want_fault` the 164 expected
  FAULT, and the other 61 have only `router_at`'s DONE-or-OVF. For the unchecked router, `want_done_u` covers 936 of the 941 worlds run
  (the other 5 are expected OVF). The counts by outcome are read from the committed table; that each world is in range was not checked
  in Lean before.
- **AT5.** A script reads the addresses from `run_router.c`'s `#define` lines, and the layout from a line that `RouterAt.lean` prints. The
  eleven numbers are equal: code base, `env0`, `envTop`, `envLo` and `stkLo` at full room, `rsp0`, `buf`, `bufN`, `cb`, region base, number of
  cells.

## Controls, each one change to a scratch copy
Each is predicted to fail in the one declaration named, and nowhere else. A theorem that uses a failed one still elaborates.

| id | the change | where it fails |
|---|---|---|
| AM1 | 280 becomes 272 in the premise on er | the lemma that gives `resWhy_false` its ENV bound |
| AM2 | the region is at 0x200100000000, on ENV's low end | `layS_ok`, at `env_live` |
| AM3 | the bound 15 on `ilen` is dropped | the lemma that bounds the code's bytes |
| AM4 | `want_fault` claims OVF | `want_fault` |
| AM5 | the cell address is 8 i + 8 | the lemma that reads the cells |
| AM6 | BUF is moved in a copy of `run_router.c` | AT5's script, naming `buf` and nothing else |

The predictions do not price the proof. If a theorem cannot be proved as stated, that is the finding, and the page will say so.
