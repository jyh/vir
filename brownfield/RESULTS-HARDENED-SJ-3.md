# RESULTS — STATUS-vir row 743, sum_copy's stage 4a (pinned 6d38586): the HARDENED sum_copy through x86

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (6d38586); the object, committed
before its build; bf-551 (green); ADDENDUM 1 and the red; bf-552 (the red).

| id | measured | verdict |
|---|---|---|
| SY1 | X86Sfj `cmp` 0 against the dry run. | **HOLDS** |
| SY2 | bf-551, the FIRST build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `sfj_noFaultP`, `sumcopy_x86j` on [propext, Classical.choice, Quot.sound]; token diff against `sumcopy_x86`: 614 tokens each, only the program's names and the theorem's. | **HOLDS** |
| SY3 | bf-552 (audit, `hf` dropped at line 25): `saltbuild EXIT=1`, **ONE error, at :25:62**, as placed. | **HOLDS** |
| SY4 | 2 logs (bf-551, bf-552) against the bound 2. `git diff --name-only --diff-filter=MDR 6d38586^..HEAD -- '*.lean' tools/` lists 0. | **HOLDS** |

**4 of 4 HOLD.**

## Row 743 WHOLE: hardened sum_copy through x86 under exactly the plain hypotheses
- `S2BX.sumcopy_x86j`: T's hardened mode costs sum_copy's claim NO premise at any stage (the plain claim already makes every source
  cell a byte, and buf's contents are existential in the post). What it costs is proof text: 2 `letIteT_rule` steps and T's
  16-store poison fill at entry (stage 0, 64 steps), 2 `srcR_pj` steps and 32 fill steps plus the fill's last store at the jumps
  (stage 3), renames elsewhere.
- **10 logs (bf-543..552)** against PRICE-HARDENED-NEXT's 5–9: two pins RED at their first build (SJ-0: two causes; SJ-2: one), each
  diagnosed from its log and re-pinned (SJ-0b, SJ-2b), and one red's site missed (SJ-2b SX3). Scored: SJ-0 2 hold / 1 falsified /
  1 not reached; SJ-0b 4/4; SJ-1 5/5; SJ-2 1 hold / 1 falsified / 1 not reached; SJ-2b 3/4; SJ-3 4/4.
- The price missed T's frame fill (`--poison-join` fills frame arrays with −1 at entry): the pre-pin check compared the T prints
  by LINE, and T prints the whole dispatcher on one line. Lesson: compare a T body by tokens, per block, before a pin.
- Next (row 744): ground `sumcopy_x86j` with the plain list's 25 (X86Sf's plain `sumcopy_x86` is among them), then re-run both
  censuses.
