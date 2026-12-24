# RESULTS — STATUS-vir row 771 stage 2a: the HARDENED A1 count THROUGH x86, and A1's version theorem at x86 (pinned 02700bf)

Scored by the 182nd vir head on local branch `brownfield-layer`. The order: the generator and the pin (02700bf, blind); the
objects (b5c5e67) and their one build bf-683; the backward red, committed before its build (68b82fc), and bf-684 (its log in the
commit with this file).

**A1, hardened, is proved through x86, and so is its version theorem.** `cares_count_a1_x86j_value` (S2B/X86KA1j): G at A1's
count's instance; the compiled code does not fault and returns cntA1 (`bits 32`) or takes the resource exit; its statement is G's,
IDENTICAL by `#stmt_id`. `cares_versions_a1_x86j` (S2B/Item5X86EA1j): on EVERY name (no off-bug hypothesis; *2026-12-24, after a non-author read:* the statement
has `hK : cntA1 name fn z < 2 ^ 31`, `hlab`, `hz63` and `hbyte`, so EVERY is of the bug alone; the comment above the theorem says "on EVERY name, with
name's cells bytes" and is not changed, its file being generated and built as it stands), A1's compiled count
returns cntA1 and the hardened 1.11.0 writer in a room of exactly that count returns retC (enc s); the hardened 1.12.0 size and
writer return z + 2 and the same retC (enc s); each through G at its own layout, or the resource exit.

| id | measured | verdict |
|---|---|---|
| W1 | The two committed files are the dry files byte for byte (`cmp`). | **HOLDS** |
| W2 | bf-683, the FIRST build (target Item5X86EA1j): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming either file; `ka1j_noFaultPV`, `cares_count_a1_x86j_value`, `cares_versions_a1_x86j` on [propext, Classical.choice, Quot.sound]; "STMT-ID S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.cares_count_a1_x86j_value: IDENTICAL". | **HOLDS** |
| W3 | 0 `hoff`/`cntK` tokens in either file. | **HOLDS** |
| W4 | bf-684 (audit; line 121 on 1.11.0's `Brownfield.CR.cares_rel`, one line): `saltbuild EXIT=1`, **ONE error, at :122:4** (`omega could not prove the goal`), counted in both orders (1 and 0; plain `grep -c error` 1); `cares_count_a1_x86j_value` clean, `cares_versions_a1_x86j` with `sorryAx`. | **HOLDS** |
| W5 | 2 logs (bf-683, bf-684) against the bound 4, at P2. `--diff-filter=MDR 02700bf^..HEAD` from the toplevel lists 0; with `A` added, 7 (the control). | **HOLDS** |

**5 of 5 HOLD.** The red shows the version theorem needs A1's relation: on 1.11.0's, the room bound has only an implication
guarded by the off-bug hypothesis A1 does without, and `omega` cannot use it.

## What it says, and what it does not
- Both agent-written fixes are now proved through x86 at the hardened level: B1 (row 770) and A1 (this row), each with its
  version theorem against the shipped fix, with no domain or off-bug hypothesis.
- Not yet: A1's closed witnesses and main sides at x86 (row 735's 4b/4c, row 739's V2/V3: concrete runs of the compiled code at
  real inputs), stage 2b. They exist for 1.11.0; A1's compiled code is shorter (block 8 gone), so their concrete sizes change.
