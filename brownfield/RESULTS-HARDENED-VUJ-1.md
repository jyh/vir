# RESULTS — STATUS-vir row 745, the version theorem HARDENED: item 5 at x86 over the hardened p1 and D6 (pinned 80e5d08)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (80e5d08); the object,
committed before any build; bf-599 (green); ADDENDUM 1 and the red; bf-600 (the red).

**sudo CVE-2021-3156's fix packet's item 5 holds at x86 for the HARDENED pair: on the domain where no argument hits the bug and the
joined output fits D, every terminating run of the vulnerable p1's and of the fixed D6's compiled code, each through G at its own
layout, returns user_args itself or takes the resource exit (`S2BX.unesc_item5_x86j`), from the plain theorem's hypotheses plus
`hbyte`.** `unesc_x86j_vT` is D6's hardened value on the domain, likewise.

| id | measured | verdict |
|---|---|---|
| HV1 | Item5X86Upj byte-equal to the dry run; bf-599, the first build: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; both statements = the plain ones plus the `hbyte` binder (stmt_diff.py); both on the three axioms. | **HOLDS** |
| HV2 | bf-600 (audit, `hbyte` dropped from the application of `unesc_p1_x86j_value`): `saltbuild EXIT=1`, **TWO errors**: the placed one at **:95:84** (`Application type mismatch`), and a `whnf` heartbeat timeout at **:50:0**, the declaration's docstring line: `unesc_item5_x86j` is a TERM-mode proof (`:= ⟨…, …⟩`), and its elaboration after the mismatch ran out of budget. | **FALSE as worded** (the placed error at its site; one more) |
| HV3 | 2 logs (bf-599, bf-600) against the bound 3. `git diff --name-only --diff-filter=MDR 80e5d08^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**2 of 3 HOLD; the red fired at its site and once more.**

## What it says, and what it does not
- A dropped argument in a TERM-mode proof over a large statement (1,141 tokens here) can add a heartbeat timeout at the declaration
  to the mismatch; the tactic-mode reds of this row (UJ-1, UJ-3, UPJ-1, UPJ-2) each gave exactly one. Pin a term-mode red's count
  as "the placed error, and possibly a timeout at the declaration", or make the red in a tactic-mode use.
- A LIMIT of the generator: the source's docstring of `unesc_item5_x86j` still opens with the plain name (`**unesc_item5_x86.**`):
  the token there carries a trailing dot, outside the exact map. Prose only; the declared name is the hardened one.
- Not done: m2 hardened (stages 0–4a, its value file and X86MvV), the witnesses and main sides of the hardened sudo theorems, and the
  hardened list. 21 logs so far (bf-580..600) against the row's 25–45.
