# PREDICTIONS-STEPS-STRLCPY: how soon the compiled strlcpy returns (STATUS-vir row 1009)

Written 2026-12-19, before any line of the checker or of the instance was written. Every number below comes from
`probes/steps2/strlcpy_claims.py` run on `logs/bf-1229.log`, the log of `probes/steps2/StrlcpyPaths.lean` (its output is
`probes/steps2/strlcpy_claims.out`); none was worked out by hand. The table of claims (`design_for`: which words, which rates, which
intervals) is a choice; the least `a` of each claim, the bound and the controls are derived from the prices the printer printed.

## The gap
`strlcpy_x86_reaches` says that the compiled strlcpy reaches its answer after some number of x86 steps, and gives no number.
`crc32_x86_steps` and `adler32_x86_steps` gave one for loops that count a word of the argument down. strlcpy's loops end at a byte
in memory, and the second one counts nothing down.

## What the printer shows (bf-1228 and bf-1229, the compiled dispatcher read with StepsCheck's own `cost`)
- 16 labels, 0 to 15; label 15 returns (price 818). The main code calls label 0 at price 72 with dsize in word 1, the src
  capability in words 9 (base) and 10 (length), dst's in words 7 and 8. Label 0 sets words 2 and 3 to dsize and the indices,
  words 5 (src) and 6 (dst), to 0.
- **Loop A** (`while (--nleft != 0)`), labels 2, 3, 5: word 3 (nleft) goes down by a 64-bit subtraction of 1 (label 2 tests
  `nleft - 1 = 0`); words 5 and 6 go up by a checked add of 1 (label 3). It ends when nleft - 1 = 0, or when the cell copied is 0
  (label 3's 32-bit test of a LOADED value). A trip costs 4,705 on its worst path (1,008 + 2,619 + 1,078).
- **Loop B** (`while (*src++)`), labels 12, 13: word 5 goes up by a checked add of 1. **No word goes down.** It ends when the cell
  loaded is 0 (label 12's 8-bit test of a loaded value). A trip costs 3,513 on its worst path (2,139 + 1,374).
- **What else ends both loops.** Each trip loads src at index word 5 against length word 10 (bf-1229 prints every load), and the
  word machine FAULTS on a load whose index is outside [0, length) (`stepW`, Word.lean). So every trip that goes on spends one
  unit of `length - index`, whatever the memory holds.

## What stands in the way
1. **No word counts loop B down**, so a claim linear in words of the argument cannot pay for its trip (control LX0).
2. The quantity that does go down, `toNat (len - idx)`, is a difference of two words, and the fact that it is at least 1 comes from
   a load that did not fault: neither checker reads a load.
3. Label 2's test is on `nleft - 1`; StepsCheck2 reads a 64-bit equality only of the word itself (offset 0) (control LX4).

## The route
1. A new checker, `StepsCheckL.lean`, generic: a claim is `a + rx * x + rd * d` on a box, x a word of the argument (as in
   StepsCheck2), and **d = toNat (L.toInt - I.toInt)** for an index word I and a length word L of the argument (or, with no index
   word, d = toNat L.toInt: the index taken as 0). Its arms, each the script's rule of the same name:
   - X-MOP: x follows a 64-bit add or subtraction of a constant (a mop); X-TEST: a 64-bit equality of `x + c` with a constant (ANY c),
     and ule/ult of x itself; X-CALL: a callee's x is the caller's x less c (0 <= c <= the box's low end), or a constant.
   - D-IDX: the index follows a checked add or subtraction of a constant (`AOp.add`/`.sub`: the answer's toInt is the sum, or the
     run ends in `ovf`); D-LOAD: a load whose length word is L, at index I + c with c >= 0, refines d >= c + 1 on the path where it
     does not fault; D-CALL: a callee's d is the caller's d less c (its index I + c, 0 <= c <= d's low end, its length word L);
     D-ZERO: a claim with no index word reads a constant index k as c = k.
   - CHECK: as chk2, the price so far at every node is at most the claim at the low corner of the box there; a return or a call
     fits at the four corners. No 32-bit forms; no ANY (the least table is the same with it: `strlcpy_claims.out`).
   - The start: the main code's own words are read as nothing, except the one that is L, read as L; label 0's x must be a constant
     (dsize) and its length word L. Then `Cheap (72 + a₀ + rx * dsize + rd * toNat L.toInt)` for the main code.
   `StepsCheck.lean`, `StepsRun.lean` and `StepsMop.lean` are used as they are.
2. The instance (`S2B/X86SvSteps.lean`): the 16 claims below, accepted by the kernel with dsize left a variable; then
   `strlcpy_x86_steps`, by the argument of `adler32_x86_steps` on `strlcpy_x86_reaches`'s run, the main code's L being the driver's
   `BitVec.ofNat 64 Ls` (so `toNat L.toInt <= Ls`).

## The claims (label: x word, rx, x in; d's index and length words, rd, d in; a; from strlcpy_claims.out)
| label | x | rx | x in | d = len - idx | rd | a |
|---|---|---|---|---|---|---|
| 0 | w1 (dsize) | 1,192 | all | w10 - 0 (no index word) | 3,513 | 10,008 |
| 1, 2, 3, 5 | w3 (nleft) | 1,192 | [1, 2^64] | w10 - w5 | 3,513 | 9,436 · 8,506 · 8,690 · 9,584 |
| 4, 6, 7, 8 | w3 | 0 | all | w10 - w5 | 3,513 | 8,616 · 8,690 · 7,575 · 6,423 |
| 9, 10, 11 | w3 | 0 | all | w10 - w5 | 3,513 | 5,129 · 3,812 · 2,233 |
| 12, 13, 14 | w3 | 0 | all | w10 - w5 | 3,513 | 933 · 2,307 · 2,229 |
| 15 | w3 | 0 | all | w10 - w5 | 0 | 818 |

Every d interval is [0, 2^64]. The rates are the loops' trips read off the log: rd = loop B's 3,513, rx = loop A's 4,705 less
3,513 (in loop A both nleft and d go down each trip). Label 12's a, 933, is set by the price at its first load (CHECK at d's low
end 0), not by a return: a script without the prices at the tests (adler_claims.py's) would have said 855, and 9,930 at label 0
(`strlcpy_claims.out`), a table the checker refuses.

## Predictions
| id | prediction |
|---|---|
| NL1 | `StepsCheckL.lean` names no program, takes at most 1,400 lines, and edits no existing file; StepsCheck, StepsRun and StepsMop are imported as they are. |
| NL2 | The kernel accepts the 16 claims of the table exactly as written (no `a` raised), with dsize left a variable, in less than 60 seconds; its footprint (footprint_guard, not a resident set) less than 8 GB. |
| NL3 | `strlcpy_x86_steps`: the compiled strlcpy reaches its answer within **10,083 + 1,192 · dsize + 3,513 · Ls** steps of the x86 model (72 for the main code, 10,008 from label 0, and 3 more at the machine by `s3_refines_n`'s t + 3, as for crc32_z and adler32_z), Ls the src capability's length. Its premises are exactly those of `strlcpy_x86_reaches`; it depends on propext, Classical.choice and Quot.sound at most. |
| NL4 | At the word level, from the printed prices (a path interpreter in the script, separate from its claim rules): over 3,600 runs from label 0 (dsize 0 to 11, Ls 0 to 23, the first zero at every index and nowhere), no price is over 10,008 + 1,192 · dsize + 3,513 · Ls; 209 meet it exactly, every one a run with no zero in src and dsize at least 1 that ends in a fault. The same runs go over a bound with 3,512 per cell (208), 1,191 per dsize (209) or a = 10,007 (209). Nothing is measured on machine code. |
| NL5 | At most 20 runs of Lean, from bf-1230, to the first green of `strlcpy_x86_steps`. |

## The controls, named before they are run (the a of the table kept; derived by strlcpy_claims.py)
| id | the change | must fail at |
|---|---|---|
| LX0 | rd = 0 at every label: claims in a word alone | labels 3 and 12 alone |
| LX1 | rd 3,513 is 3,512 at labels 0 to 14 | labels 3 and 12 alone (loop A's and loop B's load-and-advance) |
| LX2 | rx 1,192 is 1,191 at labels 0, 1, 2, 3, 5 | label 2 alone (nleft - 1) |
| LX3 | the checker without D-LOAD | labels 3 and 12 alone (refused: the callee's d is d - 1 on a box whose low end is 0) |
| LX4 | the checker without the offset in X-TEST (StepsCheck2's equality) | label 2 alone (refused: x - 1 on a box whose low end is 1) |
| LX5 | the length word is dst's (word 8) at every label | labels 3 and 12 alone (refused) |

In Lean each control is a label-by-label evaluation of the checker (its `chk` at that label's entry), so that a red names its labels.

## What would show it wrong
- The script's rules and the checker's arms disagree: then NL2 fails with the table as written, or a control fails at other labels.
- A load that faults costs the checker something other than the printed price at that load (the 209 runs of NL4 that meet the bound
  end in exactly that fault).
- `s3_refines_n`'s 3 does not carry over (NL3's 10,083), or a premise has to be added to the theorem (NL3).

## Not claimed, and the route not taken
- **A bound in L, the index of the first 0** (`strlcpy_x86_reaches`'s own L, L < Ls). It holds under that theorem's premises: the
  separating conjunction makes the src and dst regions disjoint, so loop A's stores and label 10's `*dst = 0` cannot move src's first
  zero. But the checker reads no memory: a bound in L needs an arm that knows which cells a load reads and that no store of the path
  reaches them. Not built here; the cap-length bound needs no such arm. Where Ls is much longer than the string the bound is loose
  (NL4's runs: 0.095 of the bound with the zero at index 0 of 23 cells, 0.928 at index 20).
- The one-rate route (d alone at 4,705 a cell) is simpler and was not taken: it charges loop B's 3,513 trip at loop A's price.
- A step is one instruction of the Lean model, not a time. Nothing is said of strlcpy as clang compiles it, and nothing is
  measured on strlcpy's machine code in this row.

## ADDENDUM 1 (2026-12-19, after the green at 788bddf3 and its non-author read; written before LX6 is run in Lean)
- **LX6, a control for CHECK** (the read's F3: no control of the six reaches the price check at tests and loads, the one arm by which
  this row's script differs from adler's). The a of loop B's two labels one less each (12: 933 → 932, 13: 2,307 → 2,306): every call
  still fits, and only the check at label 12's first load (@933, d's low end 0) refuses it. Predicted by `strlcpy_claims.py --addendum1`
  (output `probes/steps2/strlcpy_claims_add1.out`): refused at **[12]** alone; a checker without CHECK would accept it.
- **A correction to "Not claimed"** (the read's F8): "It holds under that theorem's premises" says more than is proved. A bound in L is
  ARGUED, not proved: the premises make the regions disjoint, so the stores cannot move src's first zero; nothing here checks it.
- **NL4 restated** (the read's F5): NL4 was derived at the pin and cannot fail after it. Its 209 runs that meet the bound exactly all
  have no zero in src and end in a fault, outside the theorem's premises. On the 3,312 runs that meet them (a zero in src), every run
  returns, the least slack is 78 and the largest exact / bound 0.9992 (`strlcpy_claims_add1.out`).
