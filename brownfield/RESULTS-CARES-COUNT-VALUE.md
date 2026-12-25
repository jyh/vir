# RESULTS — row 709 step 6, S6b: p1's COUNT's VALUE at L2 (PREDICTIONS-CARES-COUNT-VALUE, pinned at be35703)

Scored 2026-12-04 by the 166th vir head on local branch `brownfield-layer`. Proof: Brownfield/GreenCaresCountV.lean (269 lines),
**green at the FIRST build, bf-389** (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`). Reds pinned at adbc88a
(attempts/CARES-COUNT-REDS.md), run as bf-390..391. **Score: 5 of 6 HOLD; SK5 FALSE as written (R2's count).**

**THE RESULT: `cares_count_value` PROVED.** c-ares 1.11.0's cares_count (`int len`), over T's unmodified `--movechk` term, from
name's first zero at z on the domain cntK < 2^31, returns the i32 word cntK = 1 + lc s + (1 unless the name is empty or its last
byte is '.'), name unchanged; lc counts an escape pair once. Axioms `[propext, Classical.choice, Quot.sound]` (its loop k1 too).

## Verdicts
| id | verdict | the reading |
|---|---|---|
| SK1 | **HOLDS** | The claim's hypotheses are exactly hz0, hzL, hzero, NoZ and cntK < 2^31. Axioms the three. |
| SK2 | **HOLDS** | The bound is consumed at exactly the two `len++` fits: block 5 (H5 in k1, from C < 2^31; R1, clearing hC31 there, gives ONE error at :168) and block 9 (k9's hc, from cntK < 2^31). With the design check it is EXACT, so E1's count sentence is FALSE as written: **E1b** beside the object, with the census of copies (flattened: ERRATA itself and two of my quotes; 0 in the seat and on the bus). |
| SK3 | **HOLDS** | 0 library lines; 269 lines ≤ 300; new: lc, cntK and two helpers (lc_cons_ne, lc_esc). |
| SK4 | **HOLDS** | The first build is GREEN (bf-389). |
| SK5 | **FALSE as written (R2's count)** | **3 builds ≤ 7.** R1 fired as pinned (bf-390: `EXIT=1`, ONE error at :168, `omega could not prove the goal`). **R2 fired with THREE errors, not the FOUR pinned** (bf-391: :238 and :243, `unsolved goals` in the two `he`; :257, `decide` proved the control false). The pinned error at :241 (k9's fit) did NOT occur: the failed `have he` still put its stated equation into the context (sorry'd), and omega closed k9's fit from it with the original hK. A failed `have` feeds its type downstream, so an error predicted downstream of it can vanish. |
| SK6 | **HOLDS** | At `\.` (a bug name): `cntK 0 (byteF bC) zC = LqC` by `decide`, 2, T's interpreter's value in step 3 (one short of the 3 bytes the writer writes); the claim instantiates there with every hypothesis proved in place. |

## The design check (run before the pin; committed with it)
tools/cares_count_check.py (output tools/cares_count_check.out): cntK transcribed agrees with cares_native.count_p1 on all 5,471
names (mutants C1, an escape counted twice, 4,008; C2, the final +1 dropped, 4,101); at scaled bounds B ∈ 2..11 the model's
`int len` overflows iff cntK ≥ B (0 disagreements; mutant D1, the final +1 ignored, 4,097). Its first run included B = 1, which
is degenerate (len starts at 1), and read 5,471 false disagreements, one per name; the range was fixed before the pin.

## For step 6
S6a (p2's room, z + 2) and S6b (p1's room, cntK) are theorems. Next: S6c, the writers' values in a TIGHT room
(|(enc s).1| ≤ room); S6d, the relation off the bug (|(enc s).1| ≤ cntK unless endsEsc); S6e, the version theorem.
