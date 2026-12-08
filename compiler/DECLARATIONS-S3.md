# Compiler S3, the declarations (word code → x86lean `Program` over `stepP`; OBJECT-COMPILER §1 S3, C3 (a))

Written 2026-11-14 by the 76th vir head, BEFORE any S3 `.lean` file and after paris's C3 (a) landed at x86lean
**paris/c3-effects 4f08f91**: `X86/Effects.lean`, read there by `git show`, never from a working tree. Its names are final
(paris @[bus] 11-14 08:56):
- effects: `stepP_of_at`, `step_add_reg_op`, `step_test_reg_op`, `step_setcc_reg/_mem`, `step_imulr(_of)`;
- blocks: `BlockFetches`, `runBlock`, `runP_block`, `runP_block_then`, `runP_block_jcc`;
- calls: `call_ret`;
- the driver: `driver_iteration`, with `Spec.loop` unchanged.
vir's half already exists: bridge/ (`Rep`, `Apart`, `Sep`, B-3, B-4, `cell_bytes`; DECLARATIONS-S3-bridge.md). The source of S3 is
S2's word machine (VIRC/Word.lean: `WCode`, `WOpd`, `WSt` with environment ρ and continuation stack k, a function `Table`, and
the exits FAULT and OVF). Each fork below is posted with its recommendation, and the seat proceeds on the recommendation (the
08/31 law).

## The forks
- **S3-F, where ρ lives.** (a) **A STACK FRAME per function activation.** ρ's slots sit at static offsets below the frame base
  (slot i at `rbp − 8(i+1)`). `WOpd.slice off len` reads fixed offsets, and the frame size is a static bound computed by one pass
  over the body. (b) Registers plus spills. **Rec (a)**: S2 already made every offset static, and (a) needs only mov to and from
  `[rbp − c]`. Register allocation is an optimisation and is not in S3.
- **S3-K, the continuation stack k.** (a) **x86 call/ret.** `letE c₁ c₂` is `call L₁; <c₂'s code>`, where c₁ runs in the CALLER's
  frame and reads ρ. `app f x` is a TAIL CALL: it sets up a NEW frame for the callee with x as its ρ and jumps. `ret o` returns to
  the innermost pending `letE`. This is `call_ret`'s shape exactly. (b) An explicit continuation stack in memory with an
  interpreter-style dispatcher. **Rec (a).**
- **S3-R, how results come back.** A result is `List W`, whose length is static (the type's flattened size) but unbounded in
  general. (a) **A RESULT AREA**: a caller-supplied region of declared size, the max result size over the program. `ret o` writes
  there, and the continuation copies into its ρ slots. (b) rax/rdx for small results plus memory for the rest. **Rec (a)**: one
  convention, no size cases. The area is one more region in the layout premise, Apart from the rest.
- **S3-X, exits.** (a) **FAULT and OVF are labels** that write a status word to a STATUS cell (a caller-supplied cell) and return
  to the driver by restoring `rsp` from a saved slot, then `ret`. DONE is the top-level `ret` with STATUS = DONE. (b) `hlt` or
  `stopped`, which leaves the driver no exit code to test. **Rec (a)**: C0 (a)'s driver tests an exit code.
- **S3-S, stack exhaustion (NEW at S3; S2's word machine has unbounded k).** (a) **A THIRD EXIT, RES**: each frame setup checks
  `rsp − size ≥ stack_lo` and jumps to RES otherwise. The theorem gains one clause: RES is reached ONLY when the run's
  continuation depth times its frame bound exceeds the declared stack region. (b) Fold it into OVF, which would break S2's OVF
  clause ("only where an IR step would compute an int outside the range"). (c) Assume a large enough stack as a premise on each
  run, which is a premise on dynamic behaviour rather than on placement. **Rec (a).** Answering paris's C3 (3) (STATUS-vir row 330):
  the stack is ONE region of declared size in the layout premise, Apart from every live region, the result area and the status
  cell. `call_ret`'s "slot intact" hypothesis is discharged from that Apart by bridge B-3 (2). No program lemma is involved.
- **S3-D, `app f x`'s target.** In C2's first-order fragment, f is a code label word, an index into the Table. (a) **A DISPATCH
  CHAIN**: compare the label against each table entry and `je` to it. It uses only instructions on x86lean's validated list.
  (b) An indirect `jmp` through a jump table, which needs an indirect-branch form and its validation. **Rec (a)**, with (b) NAMED
  as an optimisation. The chain's length is the table's size, a static constant.
- **S3-I, instruction selection** (no fork, stated so that a count can be read against it). `imm` → `mov r, imm64`.
  `arith add/sub/mul` → `add`/`sub`/`imul` with `jo OVF` (`step_imulr_of`: OF = CF = overflow). `lt/le/eq` → `cmp` + `setcc` +
  `movzx`. `band/bor/bnot` → and/or/xor on 0/1 words. `cat/take/drop/tag` are static rearrangements: word moves between frame
  slots, with no runtime cost model claimed. `load`/`store` → a bounds check (`0 ≤ idx < len`, two compares, `jcc FAULT`), the
  address `base + 8·idx` (`lea`), and a mov of 8 bytes. `ite`/`case` → `test`/`cmp` + `jcc`.

## The theorem's form (one ∀-program statement, K2's form)
For every program that S1's `Fragment.ok`, S2's `Fragment2.ok` and S3's predicate (`Fragment3.ok`: the frame bounds and the table
size fit the encodings) ACCEPT, under S2's layout premise extended by the stack region, the result area and the status cell, all
pairwise Apart and none wrapping past 2⁶⁴:
- a word run (S2) that reaches `done ws` is matched by a `stepP` run that returns to the driver with STATUS = DONE, the result
  area holding `ws` (bridge `Rep`), and every region's cells related by `Rep`;
- `fault` is matched by STATUS = FAULT, and `ovf` by STATUS = OVF;
- STATUS = RES occurs only under S3-S's depth condition;
- divergence is kept (at least one `stepP` step per word step).
Composed with S1 ∘ S2 (`compile_refines`), this carries an L2 triple to the machine. With C3's `driver_iteration` and vir's
`driver_l2`, it carries DEFLATE's iterate.

## Files (planned; a renamed or added file is declared here before it is scored)
A NEW lake project `s3/` beside `bridge/`, so that compiler's and bridge's counts stay put. It requires x86lean BY GIT at
**4f08f91**, re-pinned by EDIT to the merge sha when paris's C3 PR lands, and never pointed at a working tree. It requires
compiler and bridge by path. Packages are APFS-cloned, the manifest is written by edit, the toolchain check comes first (as B-5),
and the logs are `s3-NNN` through its own logged-build.sh.
`S3/Frame.lean` (frame bounds, the slot map) · `S3/Lower3.lean` (WCode → `List Instr` at addresses) · `S3/Fragment3.lean` ·
`S3/Rel3.lean` (the word-state ↔ Cpu relation, built on bridge `Rep`) · `S3/Sim3.lean` (one word step ↔ a block, by C3's block
and call lemmas) · `S3/S3.lean` (`s3_refines`).

## What would show S3 wrong (findings, never routed round)
- a lemma about ONE program (K6/K7's spirit);
- a premise on stored VALUES, or on a run's dynamic depth outside S3-S's RES clause;
- a C3 lemma re-proved inside s3/ instead of cited;
- an instruction used that is not on x86lean's validated list;
- the stack region's disjointness assumed per call rather than discharged once from the layout.

## ADDENDUM 1 (2026-11-14, the 76th head, after Frame.lean's `wid` and BEFORE Fragment3.lean): HEAD-RELATIVE ρ, which REVISES S3-F
**A first form of this addendum, never built on, is withdrawn.** It closed ρ's length with ONE parameter and result width per
table, and it claimed "the router's and DEFLATE's tables pass it". Checked the same hour: the router has no `app`, and DEFLATE's
table has three functions (pow2, strip, bit) with parameter widths 2, 4 and 3 (a fix receives its own label). So it would have
REJECTED DEFLATE. The check pointed at a simpler design:
- **ρ grows at the FRONT** (`ws ++ ρ'`, `m(…) :: ρ`, `base :: len :: ρ`), and a `slice off len` counts from the NEWEST word. So
  ρ is laid out with its newest word at the LOWEST address, and a register `envLow` points at it. `ρ[off]` is `[envLow + 8·off]`.
  A prepend of n words is `envLow −= 8n` plus the stores. **No slot address depends on ρ's length**, so S3-F's static length, its
  frame bound and a width discipline are all unnecessary. S3-F (a) is REVISED to this: the frame is the downward-growing env
  region, addressed off `envLow`.
- **`letE`** saves `envLow` (it is the continuation's ρ) and calls c₁. **`ret o`** writes its `wid o` words to the result area
  and the count to a register, and returns. The continuation restores `envLow` from the saved slot and prepends that many words.
  The count is a RUNTIME value, so a callee's result width is never needed statically.
- **`app f x`**: x's words go to the result area, `envLow` is reset to the current ACTIVATION BASE (the `envLow` the innermost
  pending `letE` saved, or the entry value), and the words are prepended, plus the label for a fix. A tail call therefore reuses its
  activation's space. A loop of tail calls runs in constant stack.
- **S3-S's RES clause, restated on the word state:** RES is reached only when the word state's size exceeds the declared stack
  region. The size is `|ρ| + Σ over k of (|ρᵢ| + c)`, with c the constant per continuation (the saved `envLow` and the return
  address). This is a measure of the state, not a premise on the run.
- **`Fragment3.ok`** checks only encodings: offsets fit the displacement form, and the table size fits the dispatch chain. It
  checks no widths. A BAD shape (S2's `none`, which no compiled typed program produces) has no x86 counterpart claimed: S3
  simulates the word steps that exist.

## ADDENDUM 2 (2026-11-14, the 77th head, BEFORE S3/Lower3.lean): the machine convention, written out
Addendum 1 left three things unstated. Each is fixed here before any code that depends on it. Each has a recommendation, and the seat
proceeds on it.
- **S3-E, instruction lengths.** x86lean's `Instr` carries its encoded length, and there is no encoder (decode is trusted to XED).
  (a) **The length is a PARAMETER** `ilen : Op → Nat`, with 1 ≤ `ilen` ≤ 15 as the only premise. Every branch uses its fixed-length
  rel32 form: `jcc` 6 bytes, `jmp`/`call` 5, `ret` 1. So no length depends on a displacement, and a sub-term's code size does not
  depend on its address. The theorem quantifies over `ilen`. (b) Model an encoder. **Rec (a)**: an encoder is not S3's subject.
  A later encoder discharges (a) by exhibiting its `ilen`.
- **S3-M, regions (REVISES Addendum 1's single stack region into TWO, plus a buffer and a control block):**
  ENV (ρ's words, growing down, `envLow` in **r12**), the x86 STACK (`rsp`: per pending `letE`, the saved `envLow` and the return
  address, 16 bytes), BUF (the operand buffer and result area of S3-R in one region; base in **r14**), and CB (a control block; base in
  **rbx**: `[rbx]` STATUS, `[rbx+8]` the saved driver `rsp`, `[rbx+16]` ENV's low bound, `[rbx+24]` STACK's low bound). The result
  COUNT travels in **r13**. Temporaries are rax, rcx and rdx. All four regions are pairwise Apart, Apart from every live L2 region, and
  do not wrap.
- **S3-L, the code shape.** Code for a sub-term is generated at a known address with every sub-term's code placed CONTIGUOUSLY (an
  out-of-line `letE` body sits after its continuation's code, which never falls through). Operands are evaluated into BUF at a static
  slot: `slice` copies from `[r12 + 8(off+j)]`; `arith` evaluates `a` at slot t and `b` at t+1, then add/sub/imul + `jo OVF`, or
  `cmp` + `setcc` into a zeroed rcx (lt/le/eq), or `cmp` + `cmovle` (max), or and/or; `bnot` is `1 − x` by `sub`; `cat` places `b` at
  t + `wid a`; `drop` moves words down; `tag` writes the tag at t and the padding after `a`. BUF's static need is `need o`, a function
  of the operand, which `Fragment3.ok` bounds.
  `letE c₁ c₂`: a STACK check, `push r12`, `call c₁`, `pop r12`, then a LOOP prepends r13 words from BUF to ENV (the only loop in a
  step: the count is a runtime value by Addendum 1). `ret o`: o into BUF, `r13 := wid o`, `ret`. `app f x`: f into BUF and then rdx,
  x into BUF, `r12 := [rsp + 8]` (the activation base), then a dispatch chain whose entry i prepends x's `wid x` words (plus the
  label for a fix: it is ρ's LAST word) and jumps to body i. The top level enters through a stub that saves `rsp` to `[rbx+8]`,
  pushes r12 and calls the body, so `[rsp + 8]` always exists. FAULT, OVF and RES write STATUS, reload `rsp` from `[rbx+8]` and `ret`
  to the driver. DONE is the stub's `ret` after STATUS := DONE.
- **S3-S restated (REVISES Addendum 1's measure into an UPPER BOUND over two regions).** ρ and the continuation environments SHARE
  ENV words (`letE` gives c₁ the same ρ), so ENV's occupancy depends on the run's history, not only on the word state. What is
  claimed: RES is reached only when `8·(|ρ| + Σ over k of |ρᵢ| + n)` exceeds ENV's size for the n words being prepended, or
  `16·(|k| + 1) + 8` exceeds STACK's. Sharing only lowers occupancy, so this is the true bound's contrapositive and is still a
  measure of the state.

## ADDENDUM 3 (2026-11-14, the 77th head, after Lower3's first green and BEFORE any Rel3 code): two small facts of the code shape
- **S3-E, clamped.** An instruction's length is `max 1 (…)`, the rel32 branch lengths or `ilen`. Positivity is then a fact, and no
  proof splits over x86lean's `Op` (a `split` over that match hit Lean's recursion limit in s3-005). Under Addendum 2's premise
  1 ≤ `ilen` the clamp changes nothing.
- **The program is ONE contiguous placement** (`allCode`, `lower3 = asm base allCode`): entry stub, FAULT, OVF, RES, main, then the
  table's bodies in order. Instruction fetch is proved once, by `CodeAt` over that list, given that its total size is below 2⁶⁴
  (`asm_nodup`, `at?_of_nodup`). It is then split per piece by `codeAt_left`/`codeAt_right`.

## ADDENDUM 4 (2026-11-14, the 77th head, before any proof about arithCode): register operand forms
S3-L's arithmetic now loads BOTH operands (BUF slots t and t+1) into rax and rcx and uses register forms: add/sub/cmp/and/or
`rax, rcx`, `imul rax, rcx`; lt/le/eq set rdx (zeroed first, since rcx holds an operand); `bnot` loads x into rcx and computes
`1 − x` as `sub rax, rcx`. x86lean states its equations for the reg-reg forms of sub, cmp, and and or, not for reg-mem. With these
forms every arithmetic step is one of x86lean's lemmas, cited and not re-proved. No count or claim depended on the earlier forms.

## ADDENDUM 5 (2026-11-14, the 77th head, before any proof about a room check): register forms in the room checks
x86lean states SUB and CMP for reg,reg and reg,imm, not reg,mem (Addendum 4's reason). So the three room checks load their bound
into a register first. ENV room: `ld rcx [rbx+16]; mov rax, r12; sub rax, rcx; cmp rax, 8n; jb RES`. STACK room: the same over
`[rbx+24]`, rsp and 16. The runtime prepend after a `letE` loads ENV's bound into rdx, because rcx carries the count. `store` reloads
base and len from ENV after its room check, which now clobbers rcx; r12 does not move before the `lea`. With these forms every
check is one of x86lean's equations plus `cc_b_of_sub` (unsigned below), cited.

## ADDENDUM 6 (2026-11-14, the 77th head, before any RES proof): ENV occupancy, measured from the entry envLow
Addendum 2's S3-S claims RES only when the word state outgrows ENV. Claiming that needs R3 to BOUND ENV's occupancy by the abstract
sizes. The bound is measured from **env0**, the envLow the driver passes at entry. env0 is a layout field, envLo ≤ env0 ≤ envTop,
and ENV's declared size is env0 − envLo. R3 gains `env0 − envLow ≤ 8·(|ρ| + Σ over k of |ρᵢ|)`. Each pending frame carries the same
bound at its saved envLow, over its own ρ and the frames outside it. The bottom frame's saved envLow is env0 exactly. So an ENV RES
before a prepend of n words is claimed only when `env0 − envLo < 8·(|ρ| + Σ|ρᵢ| + n)`. Sharing (a `letE`'s c₁ runs on the caller's ρ)
only lowers the true occupancy, so this is still Addendum 2's upper bound, now with its reference point named.

## ADDENDUM 7 (2026-11-14, the 77th head, before any load or store proof): where a capability's cells come from
A `load` or `store` reads or writes the cell `cellAddr base i` of the capability at ρ[capOff], ρ[capOff+1]. S3 relates word memory to
bytes only on the live cells (`Rep … L.live`). So the step needs that cell to be live. That is S2's invariant, not S3's: under S2's
`SRel` (its `EnvRel` and `Layout`), a capability in ρ is `(lay p, n)` for a region p of length n in σ, and S2's `store` keeps the
regions (`layout_store`: σ'.R = σ.R). So `L.live` is instantiated as bridge's `Live σ lay`, fixed for the run. `sim_load` and
`sim_store` take **CapLive**: for 0 ≤ i < len, `L.live (cellAddr base i)`. It is discharged where `s3_refines` composes with S2's
`SRel`, and it is not a premise of the final theorem. That theorem's premises stay the ones S3's main text lists, so this is not a
premise on stored values.

## ADDENDUM 8 (2026-11-14, the 77th head, before any store proof): a BAD sub-evaluation is not simulated
S2's `store` step answers OVF when the value overflows, even if the index evaluated to BAD (its pattern `_, _, _, .ovf`). BAD is a
shape no compiled typed program produces (Addendum 1), and the machine code for a BAD operand has no claimed behaviour. So
`sim_store` takes, as part of the step it simulates, that the index's evaluation is not BAD. This narrows only the steps that exist
because of a BAD shape. Steps from compiled typed programs are untouched, and the premise is discharged by S2's relation, under
which no evaluation is BAD.

## ADDENDUM 9 (2026-11-14, the 78th head, before any ret proof): the RES side of a return, and where its proof lives
A `ret o` returning into a pending frame `(c₂, ρ₂) :: k'` runs Addendum 1's RUNTIME prepend: r13 holds |ws| = `wid o`, r12 has been
restored to the frame's saved envLow `a`, and the loop's room check answers RES exactly when `a − envLo < 8·|ws|`. By the frame's
Addendum 6 bound (`env0 − a ≤ 8·(|ρ₂| + Σ over k' of |ρᵢ|)`), RES is then claimed only when the SUCCESSOR word state
`run c₂ (ws ++ ρ₂) k'` satisfies `env0 − envLo < 8·(|ws ++ ρ₂| + Σ over k' of |ρᵢ|)`, i.e. `EnvOver L (ws ++ ρ₂) k' 0`: the state
the word machine steps to outgrows ENV. A return to the entry stub (k = []) has no prepend and no RES. The proof is a new module
`S3/SimRet.lean` beside Sim3 (Sim3 is not edited for it). It cites `r3_of_prepend` by stepping through a state whose `rip` is set to
the continuation's code: every conjunct of R3 but the code one is about registers and memory, which that state shares.

## ADDENDUM 10 (2026-11-14, the 78th head, before any letE proof): the STACK RES side, stated of the successor
A `letE c₁ c₂` step goes from `run (letE c₁ c₂) ρ k` to `run c₁ ρ ((c₂, ρ) :: k)`. Its code runs STACK's room check (Addendum 5:
`rsp − stkLo < 16` ⇒ RES) before the `push r12` and the `call`. R3's frames put `rsp` at `rsp0 − 16·(|k| + 1)` (`frames_bound`), so
the check fails exactly when `rsp0 − stkLo < 16·(|k| + 2)`. That is Addendum 2's bound for the SUCCESSOR, whose continuation
list k' = (c₂, ρ) :: k has |k'| = |k| + 1: `16·(|k'| + 1) + 8` exceeds STACK's size `rsp0 + 8 − stkLo`. `sim_letE` claims RES only
under that condition (`StkOver L k'`), with memory unchanged up to the exit. On the other branch the push and the call write only
the two STACK words below `rsp`. The frames lemma then needs agreement only at and above the current `rsp` (`frames_above`), because
a frame chain reads no stack word below its own `rsp`. `sim_letE` lives in `S3/SimLet.lean`, which imports SimRet and edits neither.

## ADDENDUM 11 (2026-11-14, the 78th head, before any app proof): ERRATUM — `app` loaded its label into a register x's code clobbers
**Finding.** The main text (S3-L, `app f x`: "f into BUF and then rdx, x into BUF") and Lower3's `gen` at 75c3237 put f's label in
rdx and THEN ran x's operand code. Addendum 4's comparison code (`lt`, `le`, `eq`) writes rdx (`movi rdx 0; …; setcc rdx`), and
`evalTo_run`'s frame preserves every register except rax, rcx and rdx. So for any `app f x` whose x contains a comparison, the
dispatch read 0 or 1 in place of f's label and jumped to the wrong body: a miscompilation. Found when stating `sim_app`, before any
proof of it; no claim made so far covers `app`, so nothing proved is withdrawn.
**Correction.** f is evaluated FIRST (S2's order is kept) into BUF at slot `need x`, above every slot x's code writes. x is then
evaluated into BUF slots 0…, and rdx is loaded from slot `need x` after both: `evalTo (need x) f ++ evalTo 0 x ++ [ld rdx
[r14 + 8·need x], ld r12 [rsp + 8]]`, then the dispatch chain, which does not write rdx before its last use. The step needs
`need x + need f ≤ |BUF|`. As in Addendum 8, `sim_app` takes that f's evaluation is not BAD: S2 answers OVF for (BAD, OVF), and the
machine code of a BAD operand has no claimed behaviour. Lower3's `gen` and `gsz` change in their `app` case only, and every
`app`-free proof is unaffected. This file's main text is not edited; this addendum is its erratum.

## ADDENDUM 12 (2026-11-14, the 78th head, before Step3.lean): one step for every code form, then runs
- **`sim_step`** dispatches on the code form to the seven `sim_*` lemmas. Its RES side is stated once, of the PRE-state
  `run c ρ k`, as `ResWhy`: either `EnvOver L ρ k (grow c)`, i.e. `env0 − envLo < 8·(|ρ| + Σ over k of |ρᵢ| + grow c)`, or
  `StkOver L ((c, ρ) :: k)`. Here `grow` is the step's static prepend bound: ret o ↦ wid o, app f x ↦ wid x + 1, load ↦ 1,
  store ↦ 2, case o ↦ wid o, ite and letE ↦ 0. This is Addendum 2's S3-S with n made static. Each step's own condition implies it,
  because EnvOver is monotone in n, and a ret's or an app's successor bound counts Σ over k and not ρ, so it is only weaker.
- **`StepOk`** collects the per-step premises the lemmas take: the `need` bounds against |BUF|, CapLive (Addendum 7), and the
  operand that must not be BAD (Addenda 8 and 11). `s3_run` takes `StepOk` at every state the word run reaches. Discharging it
  from S2's `SRel` and S3's `Fragment3.ok` is the composition's job (next), and none of it is a premise on stored values.
- **`s3_run`**: for a word run `WN tbl n W Wf` from an R3 state, the machine reaches R3 at Wf in m ≥ n steps (divergence is kept:
  every word step takes at least one machine step), OR it returns RES at some reached state Wr whose `ResWhy` holds.

## ADDENDUM 13 (2026-11-14, the 78th head, before Place3.lean): lower3's placement discharges StepEnv's code facts and TblOk
`Place3.lean` proves that in `lower3 ilen tbl main base`, under `1 ≤ ilen` and the whole code under 2⁶⁴ bytes (Fragment3's encoding
facts), the entry stub sits at `base`, FAULT, OVF and RES at `C.fault`, `C.ovf` and `C.res`, main at `mainAddr C`, and table body
i at `C.body i` (TblOk, with `C.fix i` the table's flag). The sizes `ctxOf` measures in its first contexts C0 and C1 equal the
final context's (S3-E: a size depends on `ilen`, the fix flags and the table length, never on an address or a target). That is
proved by ERASURE: `AI.er` maps every jump target to 0, erasure keeps sizes, and two contexts that agree on `fix` and `tblLen`
generate the same erased code (`gen_er`). The canonical-address and layout facts of StepEnv (`ok`, `canon`, `ret_canon`) stay
premises of the driver's layout. They are facts about where the driver puts the code and data, not about the code.

## ADDENDUM 14 (2026-11-14, the 78th head, before Need3.lean): StepOk splits into a static half and S2's half
- **Static (S3's own; this file).** `needW c` is the largest BUF demand any step of c makes (ret o ↦ need o; app f x ↦ need x +
  need f; store ↦ max(need idx, 1 + need v); and so on through the sub-codes). `Fragment3`'s BUF clause is `needW main ≤ |BUF|`
  and `needW b ≤ |BUF|` for every table body b. `NeedOk` (the current code and every pending continuation's code within |BUF|) is
  preserved by every word step (`needOk_step`), because a successor's codes are sub-codes, pending codes, or table bodies. So it
  holds at every reached state, and it gives StepOk's `need` conjuncts.
- **S2's half (next).** CapLive and the not-BAD operands come from S2's `SRel` at the same reached state. Take `L.live := Live σ lay`
  (S2's store keeps σ's regions, `layout_store`). `cap_lookup` gives the capability words at the offsets `lower2T` emits, and
  `WOut` gives "OVF or ok" for every typed operand. `StepSem` names that half, and `stepOk_of` composes the two.

## ADDENDUM 15 (2026-11-15, the 79th head, before Cross3.lean): the compiler from the SOURCE to x86, one statement
`Cross3.lean` composes S1 ∘ S2 (`VIRC.compile_refines`, about the source program) with `s3_refines_from_s2`, starting from
`s2_init`'s SRel. It adds no premise of its own beyond the union of the two: the source side's (⊢₂ typing, C2, S2's predicate,
caller values, `EnvRel`, `Layout`, `MemRel`, table < 2⁶⁴), and S3's (layout `L.Ok`, canonical addresses, the stub's return point,
`DriverCall` on the caller words, Fragment3's static clauses, and L.live ⊇ `Live σ lay` at the start store).
- **`lift3`**: a word run of k steps from main's start, `WN T k W₀ W'`, is matched by a machine run of m ≥ k + 3 steps ending in
  R3 at W', or by RES at some reached word state whose `ResWhy` holds (ENV or STACK outgrown, the only reason RES can occur).
- **`compile_x86`**, three clauses about the source run `instL 0 vs e` from σ, each concluding "∃ m, the machine after m steps is
  R3-related to a word state W' with P W' ∨ RES with ResWhy at a reached word state":
  (1) a run that FINISHES with `ret a`, a evaluating to w: P W' = W' is `done ws` with `VRel … σ' τ (valOf w) ws`, or W' is OVF;
      (R3 at `done ws` is: returned with stDone, r13 = |ws|, the words at BUF);
  (2) a run that FAULTS: P W' = W' is FAULT or OVF;
  (3) n source steps: m ≥ n, or W' is OVF.
  The OVF exit is the int-range stop S2 already has; `compile_noovf`-style lemmas remove it per program, and none is used here.

## ADDENDUM 16 (2026-11-15, the 79th head, before Fragment3.lean): `Fragment3.ok` as a Bool, and what it leaves out
- **`Fragment3.ok ilen tbl main base N : Bool`** is the conjunction of the static premises `compile_x86` and `s3_refines_from_s2`
  take about the code: `bytes C (allCode C tbl main) < 2⁶⁴` with C = `ctxOf ilen tbl main base`, `tbl.length < 2⁶⁴`,
  `needW main ≤ N`, and `needW b ≤ N` for every table body b. **`fragment3_sound`**: ok = true ⇒ those four premises, so a
  concrete program discharges them by evaluating one Bool.
- **Left out, each stated:** (a) `1 ≤ ilen o` is a fact about the encoder length function, quantified over every `Op`, not about
  the program, and stays a premise; (b) the main text's displacement clause (offsets fit the disp32 form) is NOT used by any S3
  theorem, because x86lean's `Instr` carries the displacement already sign-extended to 64 bits (X86/Syntax.lean:55); it is an
  ENCODING fact that S4 (bytes) owes, and this Bool does not claim it; (c) the main text's dispatch-chain clause is subsumed by
  `tbl.length < 2⁶⁴` and the code-size bound (Place3). The main text is not edited; this addendum records the change.

## ADDENDUM 17 (2026-11-30, the 107th head, before any S3 layer file): the fixed-width layer's S3 lowering (OBJECT-MODINT §5)
Written after S2's word lowering of `Op.m` (`WCode.mop`, STAGE-S2) and BEFORE any S3 file has a `mop` case. ml-018 measured that
`s3/` does not build against that compiler: Lower3 (3 matches) and ReadOnly (2) lack the case, and nothing downstream was reached.
- **Shape.** `gen C pc (.mop q os k)` follows `.load`:
  - evaluate operand i into BUF slot i (`evalTo C i oᵢ`, at most two operands);
  - run the operator's code, which reads the slots into `rax`/`rcx`, leaves the answer in `rdx`, and jumps to `C.fault` at its
    §3 condition;
  - push `rdx` with `.load`'s tail (`envRoom C 1`, `lea r12`, `st r12 0 rdx`);
  - then `gen` k.
  No new register, status word or exit is introduced.
- **The two re-normalisations (§5, as written).** A `bits w` value is held zero-extended.
  - `zx w` is the and-mask: `movi rcx (2^w − 1); and rdx, rcx`. The mask is a full 64-bit immediate, so w = 32 needs no special
    case (an imm32 `and` would sign-extend 2³² − 1 to all ones).
  - `sx w r` is `shl r, 64 − w; sar r, 64 − w`.
  - At w = 64 both are empty.
- **Per class** (the operand values are the zero-extended words; every form is a 64-bit register form):
  - `bin add/sub/and/or/xor`: `ld rdx s0; ld rcx s1; OP q rdx, rcx`, then `zx w`. `mul`: `imul q rdx, rcx`, then `zx w`.
  - `un neg/not`: `ld rdx s0; OP q rdx`, then `zx w`.
  - `cmp eq/ult/ule`: `movi rdx 0; ld rax s0; ld rcx s1; cmp q rax, rcx; setcc (e/b/be) dl`. `slt/sle`: the same after
    `sx w rax; sx w rcx`, with `setcc (l/le)`.
  - `zext p`: `ld rdx s0` (the word is already the answer). `trunc p`: `ld rdx s0`, then `zx lo`. `sext p`: `ld rdx s0`, then
    `sx lo rdx`, then `zx hi`.
  - `ofInt w`: `ld rdx s0`, then `zx w`. `toIntS w`: `ld rdx s0`, then `sx w rdx`. `toIntU v`: `ld rdx s0`.
  - `chk shl/lshr/ashr`: `ld rdx s0; ld rcx s1; cmp q rcx, w; jae FAULT`. For ashr add `sx w rdx`. Then `shl/shr/sar q rdx, cl`,
    then `zx w`. The amount is checked below w ≤ 64 first, so the machine's count mask never acts.
  - `udiv/urem`: `ld rax s0; ld rcx s1; test q rcx, rcx; jz FAULT; movi rdx 0; div q rcx`. The quotient is moved to rdx
    (`mov q rdx, rax`) for udiv; the remainder is already in rdx for urem.
  - `sdiv/srem`: `sx w rax; sx w rcx; test; jz FAULT`. Then INT_MIN_w / −1: `cmp q rcx, −1; jne +; movi rdx (INT_MIN_w as 64
    bits); cmp q rax, rdx; je FAULT`. Then `cqo; idiv q rcx`, the answer to rdx, then `zx w`. At w = 64 the guard is what stops
    the machine's `#DE`; at w < 64 it implements §3's fault, which the 64-bit `idiv` alone would not take.
  - `nsw` at w < 64: `sx w` on both operands; the 64-bit op cannot overflow at w ≤ 32 (a product of two 32-bit signed values
    stays within ±2⁶²); then the fit test `mov q rax, rdx; sx w rax; cmp q rax, rdx; jne FAULT`; then `zx w`. At w = 64: the op,
    then `jo FAULT`.
  - `nuw` add/mul at w < 64: the op on the zero-extended words; then `mov q rax, rdx; shr q rax, w; test q rax, rax; jnz FAULT`.
    At w = 64: add then `jb FAULT`; mul as `mov q rax, rdx; mul q rcx; jo FAULT; mov q rdx, rax`. `subNuw`: `cmp q rdx, rcx;
    jb FAULT` before the sub, at every width.
- **The x86 forms, all 64-bit:**
  - mov r,m · m,r · r,r · r,imm;
  - add/sub/and/or/xor r,r · cmp r,r · cmp r,imm · test r,r;
  - imul r,r · neg r · not r;
  - shl/shr/sar r,imm · r,cl;
  - setcc r8;
  - jcc rel32 (o, b, ae, e, ne, z, nz);
  - mul r · div r · idiv r;
  - cqo.
  - No 8-, 16- or 32-bit form is used, so §5's per-operator record of narrow forms is EMPTY. Every row is in x86lean's K
    roster at s3's pin (`p1/roster.tsv`, by mnemonic, shape and width; my reading). Whether each row is in the DIFFERENTIALLY
    TESTED set is x86lean's instrument to say (`scripts/claimed_forms.py` over its built diff binary), and it is asked of its
    seat.
  - **DEFAULT** while that answer is out: build on this list. Any form reported untested is declared OUT and replaced before
    its class is built, never emulated in silence.
- **Representation lemmas**, each GENERIC in w (w ≤ 64), never per width:
  - `zx w (rep a OP rep b) = rep (a OP b)` for add, sub, mul, and, or, xor, neg and not;
  - `sx w (rep a)` is `a.toInt` as a 64-bit word;
  - the compare, shift, division and fit-test equivalences on those words.
  - `bv_decide` is not used: the spike's finding stands (row 499); its SAT path rests on a native axiom.
- **Staged by class.** `Fragment3.ok` gains `MOp.s3ok q` over every `mop` in the code. A class is accepted only once its
  simulation case is proved. So `s3_refines` never claims a class whose case is open, and each class lands red-first on a
  mutant of its own sequence. Until the first class lands, `s3ok` is false everywhere, and every `mop` case in S3's functions is
  total and claims nothing.
- **What would show this wrong:** a form outside the roster, or a narrow form; a lemma stated for one width only where the
  generic one exists; an S3 theorem that covers a class whose case is not proved; `bv_decide` in a scored file.

### 17a (the same day, appended after its ask was answered and the staging was built; the text above is not edited)
- **The forms, answered by x86lean's own instrument** (its seat, bus @117,160,514): all 39 forms are TESTED at `6f85116`.
  - The method: `claimed_forms.py` over the built diff binary (504 of 525 rows). Then each vector's BYTES were classified, so
    every form has a 64-bit witness id, and each witness exists byte-identically at the pin.
  - No form is OUT.
- **A LIMIT, which predates the layer:** the roster has no register column.
  - The integer vectors name only rax, rcx, rdx, rbx and rsp. So S3's `r12`–`r14` operands, a `setcc` into a register other than
    al, and a backward `jcc rel32` were never run differentially. S3's jumps to FAULT are backward, because FAULT is placed
    before main.
  - This holds of S3's existing code too, so it is S3's limit, not the layer's. x86lean's seat is adding those vectors (its D413).
- **The staging, as built:**
  - `s3ok q` is false for every class.
  - An unaccepted class's BUF demand (`needMop`) is 2⁶¹ words, which no layout satisfying `Lay3.Ok.buf_nowrap` can hold.
  - So the roots' BUF premise refuses every layer program, and `sim_step`'s `mop` case closes by that contradiction.
  - `mop_refused` (s3/S3/Need3.lean) states it as a theorem.
  - No root's statement text changed: the device is in the definitions of `needW` and `StepOk`.
  - A class becomes `s3ok` in the same commit that proves its simulation case, red first on a mutant of its own sequence.

## ADDENDUM 18 (2026-11-30, the 108th head, before any `mop` simulation proof): the first classes, `bin` and `un`
- **The operands are ANY words.** S2 reads an operand word at `bits w` by `setWidth w` (`decW`), and nothing in S2's step says
  the word is zero-extended. So the simulation cites the representation lemmas in their GENERAL form, still generic in w ≤ 64:
  for any words x and y, `zx w (x OP y) = rep (x[w] OP y[w])`, where `x[w]` is `x.setWidth w` (ModRep `zx_bin`, `zx_un`).
  Add. 17's forms on `rep a` and `rep b` are the special case, and they stay.
- **Where the operands go (a code change, stated).** `evalArgs C t os` becomes `evalTo C t (catOf os)`. `catOf` nests the
  operands as `cat`s ending in `imm []`.
  - So operand i+1 goes at slot t plus the widths before it, as `cat` places its second part, and S2's `evalWL ρ os` is
    `evalW ρ (catOf os)`. The operand run is then `evalTo_run`'s, with no new proof.
  - When every operand is one word, the instructions are exactly Add. 17's (operand i at slot i).
  - Otherwise Add. 17's code would have written a two-word first operand's second word under the second operand. S2 reads the
    concatenation, so the new form is right for every shape, and it refuses none.
  - An accepted class's `needMop` is `max |q.args| (need (catOf os))`.
- **One simulation, with a contract per class.** `sim_mop` proves the step once, for every class, from `OpSim C p q`:
  - from any state whose BUF slots 0… hold words xs that `decWL q.args` reads as cs, the operator's code reaches its end with
    `encW r` in rdx when `q.apply cs = some r`, or reaches `C.fault` when it is `none`;
  - memory is untouched, and registers other than rax, rcx and rdx are kept.
  - Then `.load`'s push tail, as in `sim_load`. A class is accepted (`s3ok`) only with its `OpSim` proved.
- **The first classes:** `bin` (add, sub, mul, and, or, xor) and `un` (neg, not), at every width, by the general lemmas.
  - The x86 step equations they add: xor r,r; imul r,r into rdx; neg r; not r. Each is x86lean's own (`step_xor_reg_reg`,
    `step_imulr`, `step_neg_reg`, `step_not_reg`), cited, never re-proved.
  - `mop_refused` is restated for the classes not yet accepted (`s3ok q = false`).
- **The mutant, predicted before it is built.** `s3/mutants/Lower3-nozx.lean` is Lower3.lean with ONE change: `zx w` is dropped
  from the `bin` and `un` sequences. It is swapped in for one logged build, then Lower3.lean is restored from git and the tree
  rebuilt green.
  - PREDICTED: red at `opSim_bin` and at `opSim_un` (the rdx equation, false at w < 64), and at no other declaration.
- **What would show this wrong:** a class `s3ok` without its `OpSim`; a `sim_mop` premise about operand shape that S2 does not
  supply; the mutant green, or red anywhere but the two predicted places; a lemma stated only for zero-extended operands where
  S2 supplies any word.

### 18a (the same day, appended after the mutant ran; the text above is not edited)
- **The mutant's declarations were as predicted; its location inside them was NOT.** `ml-mutant-nozx` (EXIT=1) is red at
  `opSim_bin` and `opSim_un` and nowhere else (4 errors, all in SimMop; nothing downstream of it was built). But each proof failed
  first where it READS the sequence (the code-shape step, then the end address), not at the rdx equation the parenthesis named.
  A failure there would also fire on a harmless rewrite of the sequence, so it shows only that the proof is tied to the code.
- **So a second stage, in the S2 precedent's form:** `mutants/SimMop-nozx-thm.lean` re-reads both proofs against the mutant
  sequence, so the build reaches the one claim left. `ml-mutant-nozx-thm` (EXIT=1) has exactly 2 errors, the rdx `rfl` in each,
  with the goals `binW o x y = encW (.bits w (o.ap …))` and `unW o x = encW (.bits w (o.ap …))`. That stage's prediction was
  written before its build, and it held. Under the mutant the claim is false at w < 64, not merely unproved.
- **For the classes still to come:** predict the mutant's first failing STEP inside the declaration, not only the declaration.

## ADDENDUM 19 (2026-11-30, the 108th head, before any `trunc` or `ofInt` proof): the one-operand classes that need no premise
- **One lemma for every one-operand class whose code is `ld rdx s0` followed by a tail.**
  - `TailRun C p tl f` says that from ANY state, `tl` maps rdx to `f rdx`, leaves memory untouched, and keeps every register but
    rax, rcx and rdx.
  - `opSim_ld1` proves `OpSim` for a class q from four facts: `q.args = [b]`; `mopCode C q = ld rdx s0 :: tl`;
    `TailRun C p tl f`; and, for every word x that `decW b` reads as c, `q.apply [c] = some r` with `encW r = f x`.
- **`trunc p`** has tail `zx lo` and f = `zxW lo`. The lemma is `zx_trunc`: `zxW lo x = rep ((x[hi])[lo])`, because lo ≤ hi.
- **`ofInt w`** has tail `zx w` and f = `zxW w`. The lemma is `zx_ofInt`: `zxW w x = rep (ofInt w (toInt x))`. Its proof is
  `ofInt n z = (ofInt 64 z)[n]` for n ≤ 64, by core's `Int.emod_emod_of_dvd` and `Int.toNat_emod`.
- Both are right on ANY operand word, so they need no premise. Both become `s3ok` in the same commit as their proofs.
- **The mutant, predicted before it is built.** `mutants/Lower3-nozx2.lean` drops `zx` from the `trunc` and `ofInt` sequences.
  - Stage 1 is the mutant alone. PREDICTED: red at `opSim_trunc` and `opSim_ofInt` and nowhere else. The first failing step is
    the code-shape argument (`mopCode … = ld … :: zx …` by `rfl`).
  - Stage 2 is `mutants/SimMop-nozx2-thm.lean`, which re-reads both against the mutant (empty tail, f = id). PREDICTED: red at
    the same two declarations and nowhere else, at the value equation `encW r = x`, which is false at w < 64.
- **Not here: the classes Add. 17 sequences correctly ONLY on zero-extended words.** Those are `zext`, `toIntU`, `cmp`
  eq/ult/ule, the shift amount and `lshr`, `udiv`/`urem`, and `nuw`.
  - The default for them is that the representation invariant (each `bits w` operand word is `encW` of its value) becomes a
    `StepSem` conjunct, discharged from S2's `SRel` in `stepSem_of_srel`.
  - Its own addendum comes before the first of them.
  - `sext` and `toIntS` need `sx` (shl/sar) and come after this.

### 19a (the same day, after ml-028 built the classes green and BEFORE the mutant's build; the text above is not edited)
- **A refinement of stage 1's predicted STEP, from how `opSim_ld1 rfl rfl (tailRun_zx …)` elaborates.** The tail `tl` is
  implicit, and the code-shape `rfl` FILLS it from the mutant's code (the empty tail), so that `rfl` succeeds.
  - The mismatch then surfaces at the next argument: `tailRun_zx`, a `TailRun … (zx lo)` where `TailRun … []` is expected.
  - REFINED PREDICTION: stage 1 is red at `opSim_trunc` and `opSim_ofInt` only, each at its `tailRun_zx` argument, not at
    the `rfl`. If the error is at the `rfl`, Add. 19's wording was right and this refinement was wrong.
- Stage 2's prediction and the declaration-level prediction are unchanged. `tailRun_nil` (`TailRun C p [] id`, needed by stage
  2 and later by `zext`/`toIntU`) joins SimMop before the mutant runs.

## ADDENDUM 20 (2026-11-30, the 108th head, before any `sx` proof): `sext` and `toIntS`, by `sx`, on any word
- **`sx w r` at w < 64** is `shl q r, 64 − w; sar q r, 64 − w`. Each step is x86lean's `step_shift_reg_nonzero`, because the
  masked count 64 − w is 56, 48 or 32 and never 0. `sar` at q is `sshiftRight` (`sar_q`: `signExt .q` is the identity).
- **`sxW n x`** is the word `sx` leaves. `sxW_eq` proves, bit by bit for 0 < n ≤ 64, that it equals `(x[n]).signExtend 64`.
  Core's `signExtend v a` is `ofInt v (toInt a)`, so:
  - **`toIntS w`** (tail `sx w rdx`): the answer `encW (.int (x[w]).toInt)` is `ofInt 64 (x[w]).toInt`, which is `sxW w x`.
  - **`sext p`** (tail `sx lo rdx ++ zx hi`): `zxW hi (sxW lo x) = rep ((x[lo]).signExtend hi)`, by `ofInt_setWidth64`.
  - Both are right on ANY operand word and need no premise. A tail is a composition (`tailRun_append`, f₂ ∘ f₁).
- **The mutant, predicted before it is built.** `mutants/Lower3-nosx.lean` drops `sx` from the `sext` and `toIntS` sequences
  (sext keeps its `zx hi`).
  - Stage 1 PREDICTED: red at `opSim_sext` and `opSim_toIntS` only, each at its tail argument (19a's mechanism).
  - Stage 2 (`mutants/SimMop-nosx-thm.lean`, tails `zx hi` and `[]`) PREDICTED: red at the same two declarations only, at the
    value equation, which is false whenever the operand's sign bit at the source width is set.

## ADDENDUM 21 (2026-11-30, the 108th head, before any `zext` or `toIntU` proof): the representation invariant as a premise
- **The invariant.** `MopCanon q os ρ` says: whenever the operands evaluate to words xs and `decWL q.args` reads them as
  constants cs, then `cs.map encW = xs`. Each operand word is the encoding of the constant S2 reads it as.
  - For `int` this holds of every word. For `bits w` it is exactly "the word is zero-extended" (OBJECT-MODINT §5's
    representation).
- **Where it lives.**
  - `StepSem`'s `mop` case becomes `MopCanon` (it was `True`), so `StepOk`'s `mop` case gains it beside the BUF bound.
  - `OpSim` and `opSim_ld1` take it as a hypothesis. The six accepted classes do not use it.
  - No root's statement text changes (MI4). The roots already take `StepSem` along the run (`hsem`); only `StepSem`'s
    definition grows.
- **Where it is discharged.** In `stepSem_of_srel`'s new `mop` case:
  - S2's `opdL_sim` gives the operands' outcomes;
  - `wout_word_enc` (`wout_word` with `encW c = x` added, re-proved in S3 from `wout_int` and VRel's `bits` case; compiler/ is
    not edited) and `mop_args_enc` carry it to the list;
  - `evalWL` and `decWL` are functions, so the premise's xs and cs are those.
- **The classes it opens now:**
  - `zext p` (tail empty): `rep ((x[lo])[hi]) = x` when x is zero-extended at lo.
  - `toIntU v` (tail empty): `ofInt 64 (x[w]).toNat = x` when x is zero-extended at w ≤ 32.
- **The mutant, predicted before it is built.** `mutants/SimMop-nocanon.lean` drops the premise from `opSim_zext`'s use (it
  states the value equation for every word). The sequence is not mutated: the claim fails without the invariant, not because
  the code changed.
  - PREDICTED: red at `opSim_zext` only, at the value equation `encW (.bits hi ((x[lo])[hi])) = x`, which is false whenever
    x has a bit set at or above lo.
- **What would show this wrong:** a root whose statement text changed; `stepSem_of_srel`'s `mop` case needing anything S2 does
  not already give; a premise class accepted without the premise in its proof.

## ADDENDUM 22 (2026-11-30, the 108th head, before any `cmp` proof): the comparisons
- **The run.** `movi rdx 0; ld rax s0; ld rcx s1`, then (slt/sle only) `sx w rax; sx w rcx`, then `cmp q rax, rcx;
  setcc cc dl`. `setcc` writes the low byte of an rdx that is zero, so rdx is `boolW` of the condition (`writeView_b_bool`).
- **The conditions.** These are x86lean's `Cc.eval` on `Flags.sub`: `.e` (`cc_e_sub`, exists), `.l` and `.le` (`cc_l_sub`,
  `cc_le_sub`, exist), and two new ones from x86lean's `subCF` (`decide (uval a < uval b)`): `.b` (`cc_b_sub`) and `.be`
  (`cc_be_sub`).
- **The values** (`cmp_val`, one lemma for all five, by cases):
  - eq, ult, ule compare the RAW words, so they need the representation invariant: on zero-extended words, `x = y ↔ x[w] =
    y[w]` and `x.toNat = (x[w]).toNat`.
  - slt and sle compare the `sx`'d words, right on ANY word: `(sxW w x).toInt = (x[w]).toInt` (core's
    `toInt_signExtend_of_le`).
- **The mutant, predicted before it is built.** `mutants/Lower3-cmpunsigned.lean`: `cmpSigned` is false for every comparison,
  so slt and sle compare unsign-extended words. `opSim_cmp` reads the sequence through `cmpSigned o` and does not depend on its
  value, so the code-shape steps survive.
  - PREDICTED: red at `cmp_val` only, in its `slt` case (and its `sle` case, if Lean's bullet recovery reaches it). The eq, ult
    and ule cases and every other declaration stay green.

## ADDENDUM 23 (2026-11-30, the 109th head, before any `chk` proof): the shifts' amount check, the CL count, and `shl`
- **The run** (Addendum 17, as built): `ld rdx s0; ld rcx s1; cmp q rcx, w; jae FAULT; shl q rdx, cl; zx w`.
- **The check as one definition.** `shGuard C w` is `cmp q rcx, imm w; jae FAULT`.
  - `chkCode`'s three shift arms are restated through it. Each list is equal to the one at 766f987, so no instruction of S3's
    code changes. Place3's `mopCode_er` unfolds it.
  - The `chk` proofs go in a new module, s3/S3/SimChk.lean, which imports SimMop. `opSim_of_s3ok` moves there, and Step3
    imports it.
- **`shGuard_run`, proved once for the three shifts.** From any state whose rcx is a word y zero-extended at w, after 2 steps:
  - rip is the instruction after the check when `(y[w]).toNat < w`, and `C.fault` otherwise;
  - memory and every register are unchanged; only flags and rip move.
  - The compare reads the RAW word y, so the invariant is used here: `canon_toNat` gives `y.toNat = (y[w]).toNat`.
  - `.ae` after `cmp` is `cc_ae_sub`, the negation of `cc_b_sub` (x86lean's `subCF`).
  - The jump needs `canonical C.fault`. `OpSim` does not change. `opSim_shl` takes `canonical C.fault = true` as a hypothesis,
    and `opSim_of_s3ok` gains it as a parameter. Its one caller, Step3's `mop` case, passes `canon_of_codeAt E E.fault`, as
    Sim3's load check does.
  - No root's statement text changes (MI4). The nine accepted proofs are not edited.
- **The CL count.** x86lean has shift equations for an imm8 count only (`step_shift_reg_zero`/`_nonzero`). It has none for CL.
  Its `step` reads CL as `(getReg .b rcx).setWidth 8` and is otherwise the imm8 arm (X86/Semantics.lean, the `.shift` case).
  - S3 states one reduction, `step_shift_cl`: the CL form's step equals the imm8 form's step with that byte as the count. It is
    proved by unfolding `step`; the shift semantics is not re-proved.
  - From it, `stepP_shift_cl` gives the register, memory, stopped and rip of one step for each kind, through `shW k`
    (`<<<`, `>>>`, `sshiftRight`). It is split on a zero masked count, because an amount of 0 is legal here, so both of
    x86lean's branches are used. In the zero branch the register is written with its own value.
  - On the not-taken branch y < w ≤ 64, so the count's byte is y and the mod-64 mask never acts (`cl_count`).
- **The value.** `zx_shl`: `zxW w (x <<< k) = rep ((x[w]) <<< k)`, on ANY word x and any k, bit by bit.
- **`s3ok` grows one operator at a time.** `.chk .shl _` becomes true in the same commit as its proof. The other twelve `chk`
  operators stay false, refused by `needMop` as before.
- **The mutant, predicted before it is built.** `mutants/Lower3-shlja.lean`: `shGuard`'s `jae` becomes `ja`, so an amount equal
  to w is shifted instead of faulting. No instruction's size changes (a jcc is 6 bytes whatever its condition).
  - The proofs read the check only through `shGuard`, so no code-shape step sees the condition.
  - PREDICTED: red at `shGuard_run` only, in a single stage, at its rip equation, where the jump's condition is rewritten by
    `cc_ae_sub` and the condition is now `.a`. The claim is false there at y = w.
  - `opSim_shl`, `opSim_of_s3ok` and everything downstream use `shGuard_run` as a black box, so they stay green.
- **What would show this wrong:** a root whose statement text changed; an emitted list that differs from 766f987's; a CL equation
  that re-proves x86lean's shift semantics instead of reducing to it; `shl` accepted without the check's fault branch proved.

### 23a (the same day, after `ml-mutant-shlja`; the text above is not edited)
- **The prediction missed one location.** Addendum 23 predicted red at `shGuard_run` only. The run went red there, at the
  predicted step (the `cc_ae_sub` rewrite in its rip equation). It also went red at `chkCode_shifts`.
  - `chkCode_shifts` is the receipt that the restated lists equal 766f987's. It pins the condition `.ae`, so ANY mutant of the
    check's code reds it.
  - Its absence from the prediction is the author's miss, not the theorem's.
- **For the next shift mutants:** a mutant of the shared check reds `chkCode_shifts` too. A mutant of one arm's own code (for
  example a shift's kind or its `sx`) reds that arm's conjunct of it.

## ADDENDUM 24 (2026-11-30, the 109th head, before any `lshr` proof): one shift run for the three, and `lshr`
- **`opSim_shift`, generic over the three shifts.** Its parameters:
  - the shift kind k;
  - a pre-shift run `pre` on rdx, which keeps every other register (`RdxRun C p pre f`): `[]` with `id`, or `sx w rdx` with
    `sxW w` (`sx_run` already gives it);
  - the operator's two facts: `ap` is `none` when the amount is not below w; when it is below w and the first operand is
    zero-extended, `ap` is some r with `rep r = zxW w (shW k (f x) amount)`.
  - The run is `ldDC; shGuard; pre; shift k q rdx, cl; zx w`. It is `shl`'s proof made generic.
  - `opSim_shl` is re-derived from it. Its statement is unchanged, and so is `shGuard_run` (the `shlja` mutant's red location).
  - `apply_chk` states `chk`'s `apply` on two `bits` constants as `Option.map (.bits w) (o.ap a b)`.
- **`lshr`** is `pre = []`, k = `shr`. Its value lemma needs the invariant on the FIRST operand as well as on the amount.
  - `zx_lshr`: `zxW w (x >>> k) = rep ((x[w]) >>> k)` when x is zero-extended at w, by `toNat` (`x >>> k` stays below 2^w).
  - On a word with a bit set at or above w, `shr` moves it into the low w bits, and `zx` does not remove it.
- **The mutant, predicted before it is built.** `mutants/SimChk-lshrnocanon.lean`: `opSim_lshr`'s value fact does not use the
  invariant on the first operand (it closes the equation by `rfl` for EVERY word). The sequence is not mutated.
  - PREDICTED: red at `opSim_lshr` only, in one stage, at its value equation `rep ((x[w]) >>> b) = zxW w (shW .shr x b)`. That
    equation is false at w = 8, x = 2^8, b = 1.
  - `chkCode_shifts`, `shGuard_run`, `opSim_shift` and `opSim_shl` stay green, because no code changes.
- **What would show this wrong:** `opSim_shl`'s statement text changing; `lshr` accepted with a value lemma that does not take the
  invariant; a pre-shift run that is allowed to change rcx (the count) or the other registers.

## ADDENDUM 25 (2026-11-30, the 109th head, before any `ashr` proof): `ashr`, the last shift
- **The run** is `ldDC; shGuard; sx w rdx; sar q rdx, cl; zx w`. It is `opSim_shift` with `pre = sx w rdx` (`rdxRun_sx`,
  f = `sxW w`) and k = `sar`.
- **`zx_ashr`**, on ANY word x and any k: `zxW w ((sxW w x).sshiftRight k) = rep ((x[w]).sshiftRight k)`, through `sxW_eq`
  bit by bit.
  - Below w, a bit of the left side is bit k+i of x[w] while k+i < w, and the sign of x[w] after that, including past 64.
  - The amount's invariant is used by `opSim_shift` (the check and the count), not by the value.
- **The mutant, predicted before it is built.** `mutants/Lower3-ashrnosx.lean` drops `sx w rdx` from the `ashr` arm, so `sar`
  shifts the zero-extended word and the sign of x[w] is not copied. Following 23a, a mutant of one arm's code reds that arm's
  conjunct of `chkCode_shifts`.
  - Stage 1 PREDICTED: red at `chkCode_shifts` (its `ashr` conjunct) and at `opSim_ashr`'s code argument (`hcode`, whose
    `simp` cannot equate the mutated list with one that has `sx`). Nothing else.
  - Stage 2 (`mutants/SimChk-ashrnosx-thm.lean`, with Lower3's mutant still in; `opSim_ashr` reads the mutated code with
    `pre = []` and f = `id`) PREDICTED: red at `chkCode_shifts` again, and at `opSim_ashr`'s value equation. That equation is
    `rep ((x[w]).sshiftRight b) = zxW w (x.sshiftRight b)` on a zero-extended x, false at w = 8, x = 2^7, b = 1. Nothing else.
- **What would show this wrong:** `ashr` accepted with a value lemma stated for one width; an `sx` that changes rcx (the count);
  the guard read before the operand is sign-extended. That last is harmless here, because `sx` touches only rdx, but it is
  stated.

## ADDENDUM 26 (2026-11-30, the 109th head, before any `udiv`/`urem` proof): the unsigned division and remainder
- **The runs** (Addendum 17, as built): `ld rax s0; ld rcx s1; test q rcx, rcx; jz FAULT; movi rdx 0; div q rcx`. Then
  `mov q rdx, rax` for udiv; urem's remainder is already in rdx. No `zx`: a quotient or remainder of two w-bit values is below
  2^w.
- **The shared part as one definition.** `divPre C` is `test q rcx, rcx; jz FAULT; movi rdx 0; div q rcx`.
  - `chkCode`'s udiv and urem arms are restated through it, and Place3's `mopCode_er` unfolds it.
  - `chkCode_divs` proves both lists equal to 766f987's (23a's receipt, for these two arms).
- **`divPre_run`, once for both.** From any state with rax = x and rcx = y:
  - when y = 0, it is at `C.fault` after 2 steps, and memory and every register are unchanged;
  - otherwise, after 4 steps, rax = x.toNat / y.toNat and rdx = x.toNat % y.toNat (as words), with memory and every register but
    rax and rdx unchanged.
  - The test is `stepP_test_rr` (exists) with `cc_e_logic` (new): `.e` after `test r, r` is `decide (x = 0)`.
  - **The division step.** x86lean states the refusal law and the refused frame for `div`, and no success equation. S3 states
    `stepP_div_q` by unfolding `step` at rdx = 0 and rcx ≠ 0. There, `divPairU`'s quotient is below 2^64, so it answers. The
    step draws six oracle bits for the flags; only the registers, memory, rip and stopped are stated.
  - The proof states, as its own step, that rdx is 0 when the `div` runs.
- **`opSim_divu`, generic over the tail** (`QRRun`: after the division, the tail leaves `g rax rdx` in rdx and keeps every
  other register): udiv is `[mov q rdx, rax]` with `g q r = q`; urem is `[]` with `g q r = r`.
- **The values need the invariant on BOTH operands** (the division reads the raw words):
  - `canon_zero`: a zero-extended y is 0 exactly when y[w] is 0, so the jump is taken exactly at §3's fault;
  - `rep_udiv` and `rep_umod`: the quotient and remainder words of zero-extended x and y are `rep (x[w] / y[w])` and
    `rep (x[w] % y[w])`.
- **The mutants, predicted before they are built.**
  - `mutants/Lower3-divhi1.lean`: `divPre`'s `movi rdx 0` becomes `movi rdx 1`, so the dividend's high half is 1. PREDICTED:
    red at `chkCode_divs`, and at `divPre_run`'s step stating that rdx is 0 when the `div` runs. Nothing else (one stage).
  - `mutants/SimChk-uremquot.lean`: `opSim_urem` claims the quotient (`g q r = q`) over urem's code. PREDICTED: red at
    `opSim_urem`'s value fact only, `rep (x[w] % y[w]) = (x / y as a word)`, which is false at w = 8, x = 5, y = 2. One stage.
- **What would show this wrong:** a success equation for `div` that does not reduce to x86lean's `step`; a division accepted
  without the invariant on both operands; a quotient or remainder that needs a `zx` the code does not have.

### 26a (the same day, after the code and BEFORE either mutant is built; the text above is not edited)
- **`uremquot` is refined before its build.** As written, it changes `opSim_urem`'s tail function to the quotient. But the tail
  fact `qrRun_nil` has a type that fixes `g q r = r`, so that argument would go red BEFORE the value fact. The prediction
  "value fact only" could not hold.
- **The mutant as it will be built:** urem's tail and run are unchanged, and the witness stays the remainder `x[w] % y[w]`. Its
  equation is closed with udiv's lemma (`rep_udiv`) instead of `rep_umod`, so the value fact claims the quotient's word.
  - PREDICTED: red at `opSim_urem` only, one stage, at the value fact's equation. The expected type is
    `rep (x[w] % y[w]) = (x % y as a word)`, and the given is the quotient's equation.
  - If the red lands at the tail argument instead, Addendum 26 was right and this refinement was wrong.
- `divhi1` is built as Addendum 26 states it.

## ADDENDUM 27 (2026-11-30, the 109th head, before any `nuw` proof): `subNuw` and `addNuw`
- **`subNuw`** (every width): `ld rdx s0; ld rcx s1; cmp q rdx, rcx; jb FAULT; sub q rdx, rcx`. There is no `zx`: with no
  borrow, the difference of two w-bit values is a w-bit value.
  - `rguard_run`: `cmp q r, r'; jcc cc FAULT` from any state is 2 steps; only flags and rip move; it is at FAULT when cc holds
    on `Flags.sub`. This is `guard_run` with a register operand.
  - The jump is taken when x.toNat < y.toNat (`cc_b_sub`). With the invariant on both operands, that is exactly when §3's
    condition `b ≤ a` fails.
  - `rep_subnuw`: when b.toNat ≤ a.toNat, `rep a − rep b = rep (a − b)` (core's `toNat_sub_of_le`, on both sides).
- **`addNuw`, w < 64**: `ldDC; add q rdx, rcx; nuwFit`, where `nuwFit` is `mov q rax, rdx; shr q rax, w; test q rax, rax;
  jnz FAULT`.
  - `nuwFit_run`: from a state with rdx = v, it is at FAULT when `v >>> w ≠ 0`, and otherwise reaches the next instruction. rdx
    is kept; rax, flags and oracle change.
  - The `shr` step is `stepP_shr_imm`, from x86lean's `step_shift_reg_nonzero`. Its count w is 8, 16 or 32 and never 0
    (`nuw_count`).
  - `.ne` after `test` is `cc_ne_logic`.
  - On zero-extended words below 2^32, `(x + y).toNat = x.toNat + y.toNat`. `v >>> w = 0` exactly when `v.toNat < 2^w`.
  - `rep_add_nowrap`: when a.toNat + b.toNat < 2^w, `rep a + rep b = rep (a + b)`.
- **`addNuw`, w = 64**: `ldDC; add q rdx, rcx; jb FAULT`. `cc_b_add`: `.b` after `add` is `decide (2^64 ≤ x.toNat + y.toNat)`
  (x86lean's `addCF`).
- `s3ok` accepts `.chk .subNuw _` and `.chk .addNuw _`.
- **The mutants, predicted before they are built.**
  - `mutants/Lower3-nuwfitw1.lean`: `nuwFit`'s count w becomes w + 1, so a sum with bit w set and nothing above it does not
    fault. `nuwFit_run` reads the code through `nuwFit`, and the count only through `nuw_count`.
    - PREDICTED: red at `nuwFit_run` only, one stage, at the first rewrite by `nuw_count` (the count's non-zero side condition).
  - `mutants/SimChk-subnuwnocanon.lean`: `opSim_subNuw`'s value fact closed by `rfl`, without the invariant.
    - PREDICTED: red at `opSim_subNuw`'s value equation only, one stage.
- **What would show this wrong:** a value lemma stated at one width; `nuwFit` accepted with its count read off the code by `rfl`
  rather than through a lemma; an `addNuw` case at w = 64 that needs a `zx`.

## ADDENDUM 28 (2026-11-30, the 109th head, before any `mulNuw` proof): `mulNuw`
- **w < 64**: `ldDC; imul q rdx, rcx; nuwFit`.
  - The step is SimMop's `stepP_imul_rr` (rdx := the low 64 bits of x · y), then `nuwFit_run` (Addendum 27).
  - On zero-extended operands below 2^32, the product is below 2^64 and does not wrap (core's `toNat_mul_of_lt`).
  - `rep_mul_nowrap`: when a.toNat · b.toNat < 2^w, `rep a * rep b = rep (a * b)`.
- **w = 64**: `ldAC; mul q rcx; jo FAULT; mov q rdx, rax`.
  - **The multiply step.** x86lean has no success equation for the one-operand `mul`. S3 states `stepP_mul_q` by unfolding
    `step`: rax := the low half of x.toNat · y.toNat, rdx := the high half, OF := (high half ≠ 0) (x86lean's `mulPair`,
    `mulOverflow`, `mulFlags`). It draws four oracle bits; registers, memory, rip, stopped and `Cc.eval .o` are stated.
  - `mul_hi_zero`: the high half's word is 0 exactly when the product is below 2^64. So `jo` is taken exactly at §3's fault,
    and with no fault the low half is the word `x * y`.
  - `jo` is `stepP_jccA` on that flag.
- `s3ok` accepts `.chk .mulNuw _`.
- **The mutant, predicted before it is built.** `mutants/SimChk-mulnuwnocanon.lean`: `opSim_mulNuw`'s w < 64 value fact closed
  by `rfl`, without the invariant.
  - PREDICTED: red at `opSim_mulNuw` only, one stage, at its w < 64 value equation.
- **What would show this wrong:** a `mul` equation that does not reduce to x86lean's `step`; `mulNuw` at w = 64 accepted
  without the `jo` branch; a w < 64 product claimed not to wrap without the invariant.

## ADDENDUM 29 (2026-11-30, the 110th head, before any `nsw` proof): `addNsw`, `subNsw`, `mulNsw`
- **The code** (Addendum 17, as built): `nswCode C o w`, with o = add, sub or mul.
  - w < 64: `ldDC; sx w rdx; sx w rcx; OP q rdx, rcx; mov q rax, rdx; sx w rax; cmp q rax, rdx; jne FAULT; zx w`.
  - w = 64: `ldDC; OP q rdx, rcx; jo FAULT`.
- **No invariant.** The operands are read through `sx` (on any word) or, at 64, as the words themselves. `opSim_nsw` does not
  use the representation invariant, as `bin` does not.
- **`opSim_nsw`, once for the three.** It is generic over o, with `nswOp o` (add, sub or mul) and the exact integer operation
  `nswZ o` (+, −, ×). §3's meaning is its hypothesis `hap`: `c.ap a b = if fitsS w (nswZ o a.toInt b.toInt) then some (o.ap a b)
  else none`. o is read from the code argument.
- **w < 64.**
  - The operand runs are SimMop's `sx_run`. By `sx_toInt`, the sign-extended word reads as the integer a[w].toInt.
  - The op step is `stepP_nsw` (new): `stepP_add_rr`, `stepP_sub_rr` or `stepP_imul_rr`, with rdx := `binW o`.
  - **Exactness** (`nsw_exact`, new, at w ≤ 32): the 64-bit result r reads as the integer `nswZ o a.toInt b.toInt`.
    - The bounds are core's `le_toInt` and `toInt_lt` for add and sub, and `le_toInt_mul_toInt` and `toInt_mul_toInt_le` for
      mul (2^(2w−2) ≤ 2^62). So nothing overflows 64 signed bits.
    - Then core's `toInt_add_of_not_saddOverflow`, `toInt_sub_of_not_ssubOverflow` and `toInt_mul_of_not_smulOverflow`.
  - **The fit test** (`sx_fit`, new, generic in 0 < n ≤ 64): `sxW n r = r ↔ fitsS n r.toInt`. The reading of `sxW n r` is
    `r.toInt.bmod 2^n` (core's `toInt_setWidth` and `bmod_bmod_of_dvd`), and `bmod`'s range gives both directions.
  - The test is `rguard_run` with `.ne` (`cc_ne_sub`, exists): at FAULT exactly when `sxW w r ≠ r`.
  - The value: `zx_run`, then `zx_bin` on the sign-extended words, with `sx_setWidth` (new): `(sxW n x)[n] = x[n]`.
- **w = 64.**
  - The op step's OF is `!fitsS 64 (nswZ o x.toInt y.toInt)`. This uses Sim3's `eval_o_add` and `eval_o_sub`, imul's
    `mulFlags (smulOverflow …)` from SimMop's `stepP_imul_rr`, and `fitsS 64 = inRange` with `inRange_iff`.
  - `jo` is `stepP_jccA`. x[64] is x itself, and the value is `zx_bin`, with `zxW 64` the identity.
- `s3ok` accepts `.chk .addNsw _`, `.chk .subNsw _` and `.chk .mulNsw _`: 11 of the 13 `chk` operators.
- **The mutant, predicted before it is built.** `mutants/Lower3-nswsub.lean` changes `chkCode`'s addNsw arm to
  `nswCode C .sub w`.
  - `opSim_addNsw` reads the code through o, an implicit that its code argument `rfl` fills. So o becomes sub, `nswOp o` still
    holds, and the run is proved for sub.
  - PREDICTED: red at `opSim_addNsw` only, one stage, at its `hap` argument. That argument compares addNsw's meaning with sub's:
    `a + b` against `a − b`, and the sum's fit against the difference's. It is false at w = 8, a = b = 1.
  - Nothing else goes red. Place3's `mopCode_er` is generic in the operator.
- **What would show this wrong:** an exactness lemma stated at one width; the fit test proved with the invariant (it needs
  none); a w = 64 case that needs a `zx`.

## ADDENDUM 30 (2026-11-30, the 110th head, before any `sdiv`/`srem` proof): the signed division and remainder, the last two
- **The code** (Addendum 17, as built): `sdivPre C w; cqo; idiv q rcx; [mov q rdx, rax]; zx w`. sdiv has the `mov`; srem's
  remainder is already in rdx. `sdivPre` is `ldAC; sx w rax; sx w rcx` and then the guard: `test rcx, rcx; je FAULT;
  movi rdx M; xor rdx, rax; not rcx; or rdx, rcx; not rcx; test rdx, rdx; je FAULT`, where M = `ofInt 64 (−2^(w−1))`.
- **The guard as one definition.** Lower3 restates `sdivPre` through `intMinW w` (the constant M) and `sdivGuard C M` (the
  nine instructions).
  - `chkCode_sdivs` proves the list equal to 0087484's, as 23a's receipt does for the shifts.
  - Place3's `mopCode_er` unfolds `sdivGuard`.
- **No invariant, and no case on w.** The operands are read through `sx` on any word, and `sx` and `zx` are empty at 64.
- **`opSim_divs`, once for both**, generic over the tail (`QRRun`, Addendum 26). sdiv is `[mov q rdx, rax]` with g q r = q;
  srem is `[]` with g q r = r.
- **`sdivGuard_run`** (new), from any state with rax = A and rcx = B:
  - at FAULT after 2 steps when B = 0;
  - at FAULT after 9 steps when A = M and B = allOnes;
  - otherwise at the next instruction after 9 steps, with only rdx changed among the registers. The two `not`s cancel (core's
    `not_not`).
  - The steps are `tguard_run` with `cc_e_logic`, `stepP_movi`, `stepP_xor_rr`, `stepP_not` and `stepP_or_rr` (all exist).
  - The zero test is `sdiv_guard_zero` (new): `(M ^^^ A) ||| ~~~B = 0 ↔ A = M ∧ B = allOnes`. It uses core's `or_eq_zero_iff`,
    `xor_eq_zero_iff`, `not_not`, `not_zero` and `not_allOnes`.
- **The guard is §3's `sdivBad`.** `sx_eq_iff` (new): `sxW n x = V ↔ x[n] = c` whenever V and c read as the same integer. So:
  - B = 0 ↔ b = 0;
  - A = M ↔ a = intMin w (`intMinW_toInt`, new, by core's `toInt_ofInt_eq_self`; and core's `toInt_intMin_of_pos`);
  - B = allOnes ↔ b = allOnes w (core's `toInt_allOnes`).
- **`cqo`** is `stepP_cqo` (new), from x86lean's `step_cqto`: rdx := the sign word of rax.
- **`idiv`.** x86lean states only the refusal law for `idiv`. `stepP_idiv_q` (new) is `step` unfolded where `divPairS`
  answers, as `stepP_div_q` is for `div`.
  - It goes through `divPairS_q` (new). With rdx the sign word of rax, rcx ≠ 0, and the truncated quotient in [−2^63, 2^63),
    `divPairS .q` answers `(ofInt 64 (A.toInt.tdiv B.toInt), ofInt 64 (A.toInt.tmod B.toInt))`.
  - The dividend reads as A.toInt (`dividendS_sign`, new). x86lean's `ofNat 64 ((z % 2^64).toNat)` is `ofInt 64 z`
    (`ofNat_emod_toNat`, new).
  - **The quotient's range.** When the guard passes, q is `(a.sdiv b).toInt` (core's `toInt_sdiv_of_ne_or_ne`). That lies in w
    signed bits, so `idiv` never refuses here.
- **The values** (`rep_sdiv`, `rep_srem`, new):
  - `zx_run`, then `zx_ofInt64` (new, from `zxW_eq` and `ofInt_setWidth64`): rdx = `rep (ofInt w q)` and `rep (ofInt w r)`.
  - With core's `toInt_sdiv_of_ne_or_ne` and `toInt_srem`, and `ofInt_toInt`: `a.sdiv b = ofInt w (a.toInt.tdiv b.toInt)` and
    `a.srem b = ofInt w (a.toInt.tmod b.toInt)`.
- **`s3ok` accepts `.chk .sdiv _` and `.chk .srem _`: all 13 `chk` operators, so every layer class.**
  - Its `| _ => false` arm and `opSim_of_s3ok`'s wildcard become redundant and are removed.
  - The staged refusal (Addendum 17: `needMop`'s 2⁶¹ words, and `mop_refused`) stays in the tree. It no longer refuses any
    class. No root's statement changes.
- **The mutant, predicted before it is built.** `mutants/Lower3-intminoff.lean` makes `intMinW w` equal to `ofInt 64 (−2^(w−1) + 1)`.
  The guard then lets INT_MIN_w / −1 through and faults at (INT_MIN_w + 1) / −1 instead.
  - `opSim_divs` reads M only through `intMinW_toInt`.
  - PREDICTED: red at `chkCode_sdivs` (the receipt; its `rfl` meets the changed constant) and at `intMinW_toInt` (the constant
    no longer reads as −2^(w−1)). One stage. Nothing else: `mopCode_er` sees the same constant on both sides.
- **What would show this wrong:** an `idiv` equation that does not reduce to x86lean's `step`; a guard proved with the
  invariant; a quotient whose range is assumed rather than derived from the guard; a case split on w.

### 30a (the same day, AFTER `ml-mutant-intminoff`; the text above is not edited): the prediction missed the module order
- **Observed:** red at `intMinW_toInt` only, with 2 errors at ModRep 448. `toInt_ofInt_eq_self`'s conclusion cannot meet
  `−2^(w−1) + 1`, and omega fails on its bound.
- **The miss:** `chkCode_sdivs` is in SimChk, which imports ModRep. ModRep failed, so the build never reached SimChk, and the
  receipt was not exercised. Addendum 30 predicted two locations in ONE stage without checking the import order. The location
  that did fire is the semantic one.
- **Not run:** a stage 2 to reach the receipt. `chkCode_sdivs` is `rfl` against 0087484's literal list, as 23a's and 26's receipts
  are, so it reds on any change to the emitted constant by construction.
- **For the next prediction:** when a mutant's predicted locations span modules, list them in import order and say which stage
  reaches each.

## ADDENDUM 31 (2026-11-30, the 111th head, before any K-M2 file): K-M2, no `int` arithmetic ⇒ no OVERFLOW check, no OVERFLOW ending
- **The object.** OBJECT-MODINT §5 K-M2, RULED as one compiler theorem: a program with no `int`-typed arithmetic compiles to code
  with no OVERFLOW check, and so it has no OVERFLOW ending.
  - "`int`-typed arithmetic" means L1's `Prim.add`, `.sub` and `.mul`.
  - The proof goes by induction over the lowering, never program by program. MI5 counts the builds of the commit range that adds it.
- **Where OVERFLOW comes from, read from the tree at f597464:**
  - S2: only `AOp.apply`'s `chk` for `.add`, `.sub` and `.mul` answers `.ovf`. Every other `evalW` case answers `.ok`, or `.bad`,
    or passes on an operand's outcome. `stepW` reaches `.ovf` only from an operand's `.ovf`.
  - `primW` emits `.arith .add`, `.sub` or `.mul` only for `Prim.add`, `.sub` or `.mul`. A layer operator FAULTS and never
    overflows (§3, ruled).
  - S3: `C.ovf` appears only in `arithCode .add`, `.sub` and `.mul` (`jccA .o C.ovf`, Lower3 lines 82–86). No other generator
    names it. (`nswCode` and `mulNuw`'s `jo` go to `C.fault`.)
- **The source predicate `Tm.noArith`** is a `Bool`, mutual over `Atom₂` and `Tm₂`, in `Tm.ok2`'s shape. It is false exactly at a
  `.prim p _` with `Prim.isArith p` (add, sub, mul), anywhere, including inside λ and fix bodies.
  - Literals, `toInt_s`, `toInt_u`, comparisons, `max`, `and`, `or`, `not`, memory and the layer all pass. Literal fit is already
    `Tm.ok2`'s static check, which is a premise.
  - Two evaluation witnesses: `Tm.noArith` is false on `run_ovf`'s program and true on a program built from compares and `max`.
- **The word predicate.** `WOpd.noOvf` and `WCode.noOvf` (Bool) are false exactly at an `.arith .add`, `.sub` or `.mul`. A table
  is ok when every entry's code is.
- **New lemmas, in s3/S3/NoArith.lean.** It is a new file. No existing file is edited except S3.lean, which gains the import.
  - `lower2A_noOvf`, `lower2L_noOvf` and `lower2T_noOvf` follow Table.lean's `lower2*_keeps` recursion: a `noArith` source with an
    ok table in gives `noOvf` code and an ok table out. They use `primW_noOvf`, `opCode_noOvf`, `placeholder` and `List.set`.
  - `evalW_ne_ovf` and `evalWL_ne_ovf`: a `noOvf` operand never evaluates to `.ovf`, in ANY environment.
  - `stepW_noovf` and `wn_noovf`, over the state invariant `NoOvfSt`:
    - for `run`, the code and every continuation's code are `noOvf`; for `done` and `fault`, True; for `ovf`, False;
    - `stepW` keeps it under an ok table, and so every word run from it stays in it.
    - They take no typing, no layout and no value premise.
  - `evalTo_ovf` and `gen_ovf`: for `noOvf` code, `evalTo {C with ovf := x} t o = evalTo C t o` and
    `gen {C with ovf := x} pc c = gen C pc c`. That is what "no OVERFLOW check" means at x86: the code never names the OVERFLOW
    exit's address. The proofs go by induction on o and on c, generalising pc. The helpers that never read `ovf` (`mopCode`,
    `ldChk`, `stChk`, `envRoom`, `stackRoom`, `prependLoop`, `prependBuf`, `dispatch`) each get a one-line lemma.
- **The theorem: `S3.compile_x86_noarith` (K-M2).** It takes `compile_x86`'s hypotheses plus `Tm.noArith e = true`, and concludes:
  - (0) for every x and pc, `gen` of main and of every table entry is the same under `{C with ovf := x}`;
  - (1)–(3) `compile_x86`'s three clauses, with every `W'.1 = .ovf` disjunct removed. RES with `ResWhy` stays the other exit.
  - The proof is `compile_x86`'s own: each OVF alternative is refuted by `wn_noovf` at the run `compile_refines` returns. It
    names no program. It neither uses nor replaces K5's semantic `compile_noovf` (`SrcInRange`).
- **The mutant, predicted before it is built.** `mutants/NoArith-mulok.lean` makes `Prim.isArith .mul` false, so the source
  predicate admits `mul`.
  - PREDICTED: red at `primW_noOvf` only, in its `mul` case, where the goal is `(WOpd.arith .mul a b).noOvf = true`. One stage:
    NoArith.lean is the only module that changes, and S3.lean is the only module that imports it.
  - Every later lemma cites `primW_noOvf`'s statement and stays green.
- **What would show this wrong:** a premise on values or on typing in `wn_noovf`; an OVF alternative closed by `SrcInRange`; a
  root's statement edited (MI4); a per-program proof.

### 31a (the same day, after ml-063 built K-M2 green and BEFORE the mutant's build; the text above is not edited)
- **The prediction missed a location, found before the build.** `noArith_rejects_mul`, Addendum 31's negative witness, decides
  `Tm.noArith` of a `mul` program to be `false`. Under the mutant, `Tm.noArith` admits `mul`, so the witness's `decide` reads
  `true`, and the witness goes red too.
- **REFINED PREDICTION, in file order and in one stage (NoArith.lean is the only module that changes):**
  - `noArith_rejects_mul`, at its `decide`;
  - `primW_noOvf`, in its `mul` case, at the goal `(WOpd.arith .mul a b).noOvf = true`.
  - Nothing else. `noArith_accepts_cmp_max` stays green, and so does every later lemma, because each cites `primW_noOvf`'s
    statement.
- If either location stays green, or a third goes red, this refinement was wrong.

## ADDENDUM 32 (2026-11-30, the 112th head, before any count by these instruments): RESULTS-18's instruments for amend-29 MI1–MI7
- **The scoring point.** amend-29 scores at the layer's close (K-M1 and K-M2 green with the axiom receipt) or at its checkpoint,
  whichever comes first. Both are reached: K-M2's receipt is ml-064 with ml-audit-022, and h111 is the 6th head with a layer log.
  - The scored sha is master **bba9714** (#115's merge). Its tree equals the scanned head 1f97c13 (`git diff` empty).
  - The pre-layer sha is **859bce8** (ERRATA-MODINT E1).
- **What the writer knew before writing this (INFORMED).**
  - h111's counts in STAGE-S3: MI1 63 (l2 6 · compiler 9 · s3 48), MI5 4, and the ml-011/ml-012 attribution note.
  - Lower3's `mopCode`, which this head read before writing: `cmp` emits `setcc cc dl`.
  - The spike's mi-s3x-006: `bv_decide` closed `sext_by_shifts` only with a native axiom.
- **This head commits no `ml-` log.** Its one control build is logged as `s3/logs/bvc-001.log`. It is counted beside, never in
  MI1 or MI2.
- **The instrument is `harness/mi_counts.py`** (new). It reads git objects at a named sha, never the working tree. Its selftest's
  arms go red on plants before any verdict is read.
- **MI1.**
  - The population is every `<project>/logs/ml-NNN.log` (three digits) at bba9714, in every project. A log outside l2, compiler,
    bridge and s3 is listed.
  - A BUILD is a log that carries a `saltbuild EXIT=N` line; it is green when N = 0. A log without that line is listed and never
    counted.
  - Beside the count, by name: `ml-audit-*`, `ml-audit-control-*`, `ml-mutant-*` and `ml-pin-*`.
- **MI2.**
  - The commits are those in 859bce8..bba9714 (merges excluded) that ADD a path `*/logs/ml-*.log`.
  - The `[h<N>]` tag is read from each subject, and the row is the number of distinct N.
  - It is read twice, for the ml-NNN population and for every ml- log. An adding commit with no tag is printed, and it makes the
    row unreadable.
- **MI3.**
  - MI1's builds are split by part: l2 → the layer; compiler → S1 and S2 (one project, not split); bridge and s3 → S3 (E1).
  - Each build log's adding commit is read for the projects whose `.lean` files it touches. A log whose commit touches another
    project's Lean files is printed with both attributions.
  - HOLDS iff S3 exceeds each other part under every printed attribution.
- **MI4.**
  - The population is every `theorem` and `lemma` in the tracked `.lean` files of l2/, compiler/, bridge/ and s3/ at 859bce8,
    outside probes/ and mutants/.
  - The statement text runs from the keyword to the first `:=` at bracket depth 0, or to a depth-0 line that opens with `|`.
    Comments are removed. Each statement is keyed by file and namespace-qualified name.
  - It is compared at bba9714 byte for byte, and again with whitespace collapsed.
  - A key that is absent at bba9714 is first searched for by name in every file, as a move, before it is called MISSING.
  - The scored roots are the names that `#print axioms` names in each project's Audit.lean at 859bce8. That set is wider than the
    roots.
  - FALSIFIED iff a scored root's text differs or the root is missing. Any change to a non-root is printed beside.
  - Selftest: a plant just before the `:=` reads DIFFER, and a plant in a proof body reads SAME.
- **MI5.** MI1's builds whose log is added by a commit in 6217def^..bba9714. The ml-pin builds in the same range are counted
  beside.
- **MI6.**
  - The census covers s3/S3/Lower3.lean at bba9714. The verdict population is every instruction form in `mopCode`'s reach: the
    definitions it names, transitively, derived from their bodies by name.
  - Each form is read with its operand size. For a constructor that carries a `Size` token (`.q`, `.d`, `.w`, `.b`), the size is
    that token. For one that carries none, it is the width of what the instruction writes.
  - `setcc` writes an 8-bit destination (`Value.writeView .b`; Sim3's `stepP_setcc`), so **`setcc` counts as an 8-bit form**.
    `cqo` writes rdx in full (64). A `jcc` writes no data, so it is a branch and has no size.
  - FALSIFIED iff any form in the reach has size 8, 16 or 32.
  - Beside, never the verdict: the same census restricted to the ALU, move, shift and division forms; `mopPre`'s whole reach
    (operand evaluation and the push tail); and the whole emitter.
- **MI7.**
  - The control is `s3/probes/BvControl.lean`. It imports `S3.ModRep` and `Std.Tactic.BVDecide`, and it lies outside the scored
    lib, which is S3.lean and what it imports.
  - Each fact is one of ModRep's hand-proved lemmas at a fixed width, stated with ModRep's own definitions and closed by
    `first | bv_decide | sorry`:
    - `sxW_eq` at n = 8, 16 and 32;
    - `zxW_eq` at 8, 16 and 32;
    - `zx_add`, `zx_sub`, `zx_neg` and `zx_not` at 32;
    - `sx_setWidth` at 32;
    - `sdiv_guard_zero`, which is already at 64.
  - The normaliser control is the spike's `a + b - b = a`, on `BitVec 64`. It is expected within the three.
  - Each fact's `#print axioms` is read in one of three ways:
    - within the three ⇒ NORMALISER;
    - an axiom whose name contains `bv_decide` or `ofReduceBool` ⇒ SAT;
    - `sorryAx` ⇒ NOT CLOSED.
  - It is built once, `logged-build.sh bvc-001 probes/BvControl.lean`, at PRIO P1.
  - HOLDS iff at least one fact reads SAT and the control reads NORMALISER. FALSIFIED iff no fact reads SAT and the control reads
    NORMALISER. UNREACHED if the control reads SAT (the instrument cannot tell the two paths apart), or if the build prints no
    axiom lines.
  - **Limits, declared.** `bv_decide` decides fixed widths only, so the layer's generic-n statements are out of its reach as
    stated, and the control instantiates them. `mul` is not tried, because a 64-bit multiplier's SAT cost is not spent on a control.
  - **Expected (INFORMED, the spike):** `sxW_eq` at 32 reads SAT.
- **What would show this wrong:** an instrument run before this addendum's commit; an `ml-` log added by this head; a verdict read
  off a selftest that did not go red on its plants.

### 17a's forms, by witness (2026-12-08, O88; appended after a non-author read of STAGE-S3; nothing above is edited)
- **17a's "39" (:328) is reproducible from no public file.** It is the measurement's headline (bus @117,160,514), and the
  witness list it rests on was posted there only. Counted from this file, Addendum 17's forms (:300-308) are **35** at the grain
  of one opcode and condition each: its `setcc r8` as the five conditions the `cmp` sequences use (:282-283: e, b, be, l, le),
  and its `jcc rel32` as five, because `z` and `nz` encode as `e` and `ne`. They are 33 with `setcc` as one form and `jcc` as
  seven, and 37 with `setcc` as five and `jcc` as seven. None of these is 39.
- **Their witnesses are 41**, the measurement's ids expanded by form: `mov r,imm` has two (`movabs_q`, b8+r io, and `mov_ri`,
  c7 /0), `cmp r,imm` three (imm8, imm32 and the accumulator form), and each shift by an immediate two (by 5, c1, and by 1,
  d1). Every id below occurs exactly once in x86lean `Tests/Vectors.lean` at 6f85116b138d, read by `git show`. A row is checked
  by `git show 6f85116:Tests/Vectors.lean | grep -n 'id := "<id>"'`, which prints the record (its bytes on that line or the next).
- No form lacks a witness, so 17a's "No form is OUT" stands, and so does its register limit (each witness's registers are in its
  asm column). The DIFFERENTIAL half, that each vector ran and agreed, is x86lean's instrument and was not re-run.

| form | witness id | occurrences at 6f85116 | bytes | asm |
|---|---|---|---|---|
| mov r,m | `mov_rm` | 1 | `488b03` | `movq (%rbx), %rax` |
| mov m,r | `mov_mr` | 1 | `488903` | `movq %rax, (%rbx)` |
| mov r,r | `mov_q` | 1 | `4889c8` | `movq %rcx, %rax` |
| mov r,imm | `movabs_q` | 1 | `48b88877665544332211` | `movabsq $0x1122334455667788, %rax` |
| mov r,imm | `mov_ri` | 1 | `48c7c078563412` | `movq $0x12345678, %rax` |
| add r,r | `add_q` | 1 | `4801c8` | `addq %rcx, %rax` |
| sub r,r | `sub_q` | 1 | `4829c8` | `subq %rcx, %rax` |
| and r,r | `and_rr_q` | 1 | `4821c8` | `andq %rcx, %rax` |
| or r,r | `or_rr_q` | 1 | `4809c8` | `orq %rcx, %rax` |
| xor r,r | `xor_rr_q` | 1 | `4831c8` | `xorq %rcx, %rax` |
| cmp r,r | `cmp_rr_q` | 1 | `4839c8` | `cmpq %rcx, %rax` |
| cmp r,imm | `cmp_ri_q8n` | 1 | `4883f9ff` | `cmpq $-1, %rcx` |
| cmp r,imm | `cmp_ri_q` | 1 | `4881f978563412` | `cmpq $0x12345678, %rcx` |
| cmp r,imm | `cmp_acc_q` | 1 | `483d78563412` | `cmpq $0x12345678, %rax` |
| test r,r | `test_rr_q` | 1 | `4885c8` | `testq %rcx, %rax` |
| imul r,r | `imul2_q` | 1 | `480fafc1` | `imulq %rcx, %rax` |
| neg r | `neg_q` | 1 | `48f7d8` | `negq %rax` |
| not r | `not_q` | 1 | `48f7d0` | `notq %rax` |
| shl r,imm | `shl_ri5_q` | 1 | `48c1e005` | `shlq $5, %rax` |
| shl r,imm | `shl_r_one_q` | 1 | `48d1e0` | `shlq %rax` |
| shr r,imm | `shr_ri5_q` | 1 | `48c1e805` | `shrq $5, %rax` |
| shr r,imm | `shr_r_one_q` | 1 | `48d1e8` | `shrq %rax` |
| sar r,imm | `sar_ri5_q` | 1 | `48c1f805` | `sarq $5, %rax` |
| sar r,imm | `sar_r_one_q` | 1 | `48d1f8` | `sarq %rax` |
| shl r,cl | `shl_r_cl_q` | 1 | `48d3e0` | `shlq %cl, %rax` |
| shr r,cl | `shr_r_cl_q` | 1 | `48d3e8` | `shrq %cl, %rax` |
| sar r,cl | `sar_r_cl_q` | 1 | `48d3f8` | `sarq %cl, %rax` |
| sete r8 | `sete_r` | 1 | `0f94c0` | `sete %al` |
| setb r8 | `setb_r` | 1 | `0f92c0` | `setb %al` |
| setbe r8 | `setbe_r` | 1 | `0f96c0` | `setbe %al` |
| setl r8 | `setl_r` | 1 | `0f9cc0` | `setl %al` |
| setle r8 | `setle_r` | 1 | `0f9ec0` | `setle %al` |
| jo rel32 | `jo_rel32` | 1 | `0f80c2000000` | `jo .+200` |
| jb rel32 | `jb_rel32` | 1 | `0f82c2000000` | `jb .+200` |
| jae rel32 | `jae_rel32` | 1 | `0f83c2000000` | `jae .+200` |
| je rel32 | `je_rel32` | 1 | `0f84c2000000` | `je .+200` |
| jne rel32 | `jne_rel32` | 1 | `0f85c2000000` | `jne .+200` |
| mul r | `mul_q` | 1 | `48f7e1` | `mulq %rcx` |
| div r | `div_q` | 1 | `48f7f1` | `divq %rcx` |
| idiv r | `idiv_q` | 1 | `48f7f9` | `idivq %rcx` |
| cqo | `cqto` | 1 | `4899` | `cqto` |
