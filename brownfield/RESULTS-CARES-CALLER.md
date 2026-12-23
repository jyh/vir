# RESULTS-CARES-CALLER: the caller's moves between the two passes of c-ares 1.11.0 as 16 instructions and a call, run (row 1147)

Scored 2026-12-22 by the 358th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-CALLER and its three addenda (the third pin: 832e2744, before any build of its three files). Five Lean runs in all: bf-1541 and bf-1542 (red, the 357th head), bf-1543 (the module), bf-1544 (the reds), bf-1545 (the probe).
The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180), public and repaired since 2016.

**In one sentence** (`caller_called`, `Brownfield/S2B/CallerCode.lean`): IF a program has at `rip` the sixteen straight-line instructions `callerL l.length` and behind them a call of 0x200000000000, the machine is not stopped, the answer cell holds Lu and the name's cells hold l (at most 2^20 cells), THEN after 17 steps the machine is the name writer's machine at its call (`Called l Lu R`, R the address behind the call) and its memory is the first machine's with seven words written.

It is a theorem of the Lean model of x86-64 that this layer uses. No byte was encoded and nothing ran on a processor. `caller_called_closed` applies it once, to a program that holds the caller alone: the premises are met there, the fourth argument cell holds a pattern before and 2 after.

**The first two builds were red, and the first two predictions were false.** The module is green at its THIRD build, in a proof of another form. The statement of `caller_called` is byte-equal in all three.

| id | prediction | outcome |
|---|---|---|
| CC1 | green at the first build | **FALSIFIED** (bf-1541: two errors; Addendum 1). |
| CC1b | the mended module green | **FALSIFIED** (bf-1542: one error, the kernel's refusal of `caller_called`; Addendum 2). |
| CC1c | the module of the third pin green, no error | **HOLDS.** bf-1543: `saltbuild EXIT=0`, `COUNTS err=0`; `Built Brownfield.S2B.CallerCode (4.6s)`. Four warnings name the module (a `rfl` that does nothing at 42:122, with its twin line; two `<;>` where `;` would do, at 48:116 and 213:35); the file stays as pinned. |
| CC2c | four own axiom lines on the three at most; no `sorryAx`; `caller_called` does not name itself | **HOLDS.** Lines 4743 to 4746 of the log: `caller_regs` and `caller_mem` on `[propext, Quot.sound]`; `caller_called` and `caller_called_closed` on `[propext, Classical.choice, Quot.sound]`. The word `sorry` occurs 0 times in the log. |
| CC4c | R1 (the caller sets rsp one word too high): ONE error in its namespace, at line 39 | **HOLDS.** bf-1544, 39:122: the `rfl` tactic fails, 35188936540168 against 35188936540160 (the two stack pointers). No other error before line 594. |
| CC5c | R2 (the closed call claims a 3): ONE error, at line 594, a type mismatch | **HOLDS.** 594:31: `h.arg3` has type `… = 2#64` and `… = 3` is expected. |
| CC6c | two errors in all in the reds file | **HOLDS.** `saltbuild EXIT=1`, `COUNTS err=2`. |
| CP1 | the probe: exactly ONE error, `(kernel) deep recursion detected` at 24:8 (`P_st`); the other five checked | **HOLDS, count, site and kind.** bf-1545: `saltbuild EXIT=1`, `COUNTS err=1`; `attempts/CallerCodeProbe.lean:24:8: error: (kernel) deep recursion detected`. No error at `P_split`, `P_rip`, `P_mem`, `P_reg`, `P_rsp`. |

**Price:** row 1146 priced the caller's code at 6 to 8 runs, this step of it at 2 to 3. Spent on this step: 5 (two red builds, the green one, the reds, the probe).

## What the kernel refused, as far as the probe says

`P_st` is the old proof's step `hst`: after the call's step is rewritten to its record, `{ e with mem := …, regs := …, rip := … }` over the sixteen's machine e, it proves `.stopped = false` of the record from the same fact about e. `stopped` is a definition and not a field. Lean's elaborator accepts the step (after `dsimp only [Cpu.stopped]`) and its kernel does not: standing alone, in a declaration of its own, the step is refused with the same message that bf-1541 and bf-1542 gave for `caller_called`.

The other four steps of that shape (`rip`, the memory, a register, the stack pointer: true fields) are checked by the kernel when they stand alone, and so is the old `split`.

- **What this does not show.** That `hst` was the only step the kernel refused inside the old proof: the probe has each step alone. Why the kernel goes deep there: the reason in CP1 (it compares the record with the run before it unfolds `stopped`) is the author's reading and was not measured. The message is a limit of the kernel's stack on this machine, and no proof that anything is false.
- **A step of the same text is green in `tail_call`** (Brownfield/WrapRun.lean line 44, over three instructions where the caller has sixteen). Without the `dsimp only [Cpu.stopped]` before it, PREDICTIONS-TAILCALL.md measured that step at about 198,400 of the elaborator's 200,000 heartbeats.

## What is new in the module

- **`callA_fields`, over ANY machine e:** behind a call of a canonical target, `stepP p e` is not stopped, stands at the target, has one word pushed under the stack pointer, the stack pointer one word down and every other register kept. Five lemmas read the record's fields over any e (`afterCall_stopped` and its neighbours), as WrapEpi.lean's four do for `ret`. Nothing in them is about the caller.
- **The run in seven lemmas** (`caller_len`, `caller_run`, `caller_split`, `caller_step`, `caller_sp`, `caller_push`, `caller_at`), each checked; `caller_called` is two lines over them.
- **The call asks no reach.** PRICE-CARES-CALLER-CODE.md wrote "not read: whether the model's call asks a reach". It was read afterwards: the model's step for this call (`stepP_callA`) asks only that the target be canonical, and `caller_can` proves that for 0x200000000000 from its being under 2^47. That page is not edited.

## What it does not say

As the module's header has it: no program with the count or a writer in it holds this list (the closed program holds the caller alone; an image with the caller is a later row); the count's run is not shown to end at the caller (the machine at the caller is a premise); there is one caller per length of name (the length is an immediate); nothing is said of registers other than r14, rbx, r12 and rsp (rax is used); the instructions are written by hand for s4/'s layout and are not the library's caller; no bytes; no processor.

R1 shows that the proof needs the stack pointer's constant. It is one mutant of one constant. R2 shows that the closed call's last clause is not met by another number.

Read by nobody but its author. The three files of the third pin are unchanged since the pin (832e2744).
