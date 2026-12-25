# RESULTS — STATUS-vir row 771 stage 1: the HARDENED A1 count's x86 stages 1–3 (pinned 402c9d0)

Scored by the 182nd vir head on local branch `brownfield-layer`. The order: the generator and the pin (402c9d0, blind); the
objects (45f3db6) and their one build bf-681; the red, committed before its build (54aa567), and bf-682 (its log in the commit
with this file).

**A1's hardened count reaches the source side.** Six files, S2B/{Typed,Statics,Env,Transfer,Src,SrcTyped}KA1j.lean, from
1.11.0's hardened six (row 735) under A1's delta: the typed lift, statics, env, the transfer of A1's hardened L2 count onto the
typed instance (`ka1j_value_typed`, value `cntA1`), and `cares_count_a1_cvj_srcInRange`. A1 DROPS 1.11.0's block 8; its lemma
is gone and block 7 jumps to len++ (8) or the return (9).

| id | measured | verdict |
|---|---|---|
| Z1 | The six committed files are the dry files byte for byte (`cmp` 6 of 6). | **HOLDS** |
| Z2 | bf-681, the FIRST build (targets SrcTypedKA1j, EnvKA1j): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the six files' own 26 printed theorems within the three axioms (10 on all three, 16 on [propext]). SrcKA1j 15 s. Warnings (not predicted): 13, including k7R's `h0`/`hpL`, unused now that block 7 no longer reaches block 8's read. | **HOLDS** |
| Z3 | 0 `cntK` tokens in the six; TransferKA1j's statement has `hK : cntA1 name fn z < 2 ^ 31` and value `BitVec.ofNat 32 (cntA1 name fn z)`. | **HOLDS** |
| Z4 | bf-682 (audit; line 57 `goR 8` → `goR 9`, one line): `saltbuild EXIT=1`, **exactly ONE error**, as pinned, with the pinned dependents (`k9R`, `k5R`, `k1B` without `sorryAx`; `k8R`, `k1R`, `k0R`, `cares_count_a1_cvj_srcInRange` with it); but at **:57:23**, the THIRD `rfl`, not the pinned :57:19. | **PART FALSE** |
| Z5 | 2 logs (bf-681, bf-682) against the bound 4, at P2. `git diff --name-only --diff-filter=MDR 402c9d0^..HEAD` from the toplevel lists 0; with `A` added, 11 (the control). | **HOLDS** |

**4 of 5 HOLD; Z4 PART FALSE (its column).** Blind, and green at the first build, as row 770's stage 1 was.

## The miss, and its rule
`goR k rfl rfl rfl ?_` checks, in order, the state's evaluation (`ha`), its tag against k (`hv`) and the k-th TESTED block's code
(`hb : (splitN 64 body).1[k]? = some c`). In row 770's red the wrong tag (6) named a real tested block, so the tag check failed:
the second `rfl`. Here the wrong tag (9) is A1's DEFAULT, which is not in the tested list (9 entries, 0–8): the lookup `[9]?`
is `none`, and the third `rfl` is where the error lands. Rule: a wrong-tag red's site is the second `rfl` when the wrong tag is a
tested block and the third when it is the default (or past the list); read the chain's length before pinning the column.

## What it says, and what it does not
- The source side needs nothing about the name's last byte: dropping block 8 removed a read and a lemma.
- Not yet x86: stage 2 (row 735's s4, witness and main side) and the versions at x86 (row 739's composition, witness and main
  side) remain.
