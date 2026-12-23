# RESULTS — STATUS-vir row 770 stage 2: the HARDENED B1 THROUGH x86, and its version theorem at x86 (pinned 289c49e)

Scored by the 182nd vir head on local branch `brownfield-layer`. The order: the generator and the pin (289c49e, blind); the
objects (8651a29) and their one build bf-679; the backward red, committed before its build (d80c575), and bf-680 (its log in the
commit with this file).

**The agent-written sudo fix B1, hardened, is proved through x86.** `unesc_b1_x86j_value` (S2B/X86Bj): every terminating source
run of B1's typed instance is matched by its compiled x86 code (G at B1's instance, one rewrite by stage 1's `bj_value_typed`),
ending at user_args itself or a resource exit, with NO domain hypothesis; its statement is G's, IDENTICAL by `#stmt_id`.
`unesc_versions_b1_x86j` (S2B/Item5X86Bj): B1 and the shipped p2, each compiled at its own layout, both return user_args itself
or take the resource exit, on every input whose joined output fits D, the bug's included.

| id | measured | verdict |
|---|---|---|
| Y1 | The two committed files are the dry files byte for byte (`cmp`). | **HOLDS** |
| Y2 | bf-679, the FIRST build (target Item5X86Bj): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming either file; `bj_noFaultPV`, `unesc_b1_x86j_value`, `unesc_versions_b1_x86j` on [propext, Classical.choice, Quot.sound]; "STMT-ID S3.B.G.compile_x86_noovf ⊒ Brownfield.S2BX.unesc_b1_x86j_value: IDENTICAL (the allowance fired 1 time(s))". | **HOLDS** |
| Y3 | 0 `NoBug`/`hnb` tokens in either file. | **HOLDS** |
| Y4 | bf-680 (audit; line 62's B1 x86 value → p1's, one line): `saltbuild EXIT=1`, **TWO errors**, not one: at **:62:76** as pinned (`Application type mismatch`: `hSD` where p1's theorem wants its domain), AND at **:17:0**, `(deterministic) timeout at whnf, maximum number of heartbeats (200000)` on the declaration; and the theorem printed **"does not depend on any axioms"**, not `sorryAx`. | **PART FALSE** |
| Y5 | 2 logs (bf-679, bf-680) against the bound 4, at P2. `git diff --name-only --diff-filter=MDR 289c49e^..HEAD` from the toplevel lists 0; with `A` added, 7 (the control). | **HOLDS** |

**4 of 5 HOLD; Y4 PART FALSE.** The red fired at its pinned site; its prediction missed what follows the first error.

## The miss, and the two rules it draws
- **Why a second error.** After the argument mismatch, the elaborator still unifies the anonymous constructor's type: p1's x86
  conclusion (over p1's typed term `eTyUpj`) against the statement's (over `eTyBj`). Both sides `whnf` toward two different large
  compiled terms, and the default budget runs out. A backward red that swaps in a theorem about a DIFFERENT large term invites a
  timeout after its first error; a red that fails before any type comparison of big terms (a dropped binder, a wrong tag) does
  not. Rule: pin such a red's count as "the mismatch, and possibly a timeout at the declaration", or choose the other shape.
- **"does not depend on any axioms" on a FAILED declaration.** The failed theorem printed no axioms at all, which reads cleaner
  than the green build's [propext, Classical.choice, Quot.sound]. Judged only by its axiom line, a broken theorem would look
  axiom-free. Rule: an axiom print is evidence only beside its log's `saltbuild EXIT=0` and 0 errors; on a red log it says
  nothing. (Not investigated further here: why this path skips `sorryAx`; the async elaboration of theorem bodies is the
  suspect, as a seat card has it.)

## What it says, and what it does not
- Row 770 is DONE: B1's hardened chain is complete through x86 (stage 1's six files, this stage's two), the first
  agent-written fix to reach the x86 layer (hardened), 4 logs for the two stages (bf-677..680).
- Not done: A1 through x86 (row 771); the plain x86 chains (row 772, held).
