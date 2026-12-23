# RESULTS-COMPOSE-MEM-T — STATUS-vir row 800: G_mem, the generic memory-carrying x86 composition

Scored 2026-12-06 by the 189th vir head against PREDICTIONS-COMPOSE-MEM-T (pin d112eb2). Two logs: bf-769 (the module), bf-770
(the red).

**`S3.B.G.compile_x86_mem` is PROVED, at its first build.** It is G with the final store tied to the word memory that R3
represents in the CPU: `Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R` on the done branch. Its binders are G's verbatim. It
names no program.

| id | measured | verdict |
|---|---|---|
| CM1 | bf-769: `saltbuild EXIT=0`; 0 errors in both orders; 0 lines containing `sorry`. | **HOLDS** |
| CM2 | Log lines 2542–2545: `VIRC.B.s2_run_R`, `VIRC.B.compile_refines_mem_R`, `VIRC.B.compile_refines_mem_noovf` and `S3.B.G.compile_x86_mem` each depend on `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| CM3 | The S3 text elaborated with the generator's two edits only; the module is the generator's output (`cmp` 0 at the pin). | **HOLDS** |
| CM4 | bf-770: `saltbuild EXIT=1`, exactly ONE error, `attempts/ComposeMemTMutS.lean:39:42` (Lean's column is 0-based: the pinned 1-based 43), "Application type mismatch: … hm' has type MemRel lay σ' m' but is expected to have type MemRel lay σ m'". 0 errors in the other order. | **HOLDS** |
| CM5 | 2 logs, against the bound of 4. | **HOLDS** |

**5 of 5 HOLD.**

## Reads
- **What changes for the 13 hardened programs:** nothing yet. Each x86 headline still states the value only. G_mem has G's
  binders, so each headline's own application can be re-pointed to G_mem. It then carries the program's final store, related
  to the CPU's memory at live addresses.
- **What a per-program read-back still owes:** R3's `Rep m' cpu.mem L.live` gives equality only at live addresses. A cell of
  σ' is live because σ'.R = σ.R (now in the conclusion) and the start store's `hlive` covers σ. A generic lemma from a
  `RegionAt` post to the CPU's words is the next piece; it serves the whole (row 801) and any of the 13.
- The red shows the done branch's memory relation comes from the proof's final store. A START-store relation cannot be
  supplied by the same proof.
