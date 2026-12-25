# PREDICTIONS-CARES-WHOLE-S2-2 — STATUS-vir row 792 S2-2: the whole's outer label loop and length test, ported with an abstract post and continuation-passing exits (pinned before its build)

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.** The
objects are committed with this file.

## The design (from RESULTS-CARES-WHOLE-S2-1 and the census in PREDICTIONS-CARES-WHOLE-S2-1)
The writer's o4V (outer loop) and v16 (the 63-byte test) are stated into the writer's OWN return: the post
`bv32 (retC (Out, Ok))` with the contents `put q0 Out fq`. They also call its exit lemmas:
- v6 and v17, the bad-name exits;
- v28 and v30, the end of the name. These go through v31, which writes the root 0, and then the return.

The whole decides its return later, at b46–b55. Its exits are, read from T (the generator refuses any difference):
- **b21 and b32** (a '.' where a label starts; a label over 63 bytes): retval := 8, then b55;
- **b43 and b45** (the name's end, by the last label or at once): a jump to b46, where the whole writes the root 0 and the
  question.

So the port makes the post ABSTRACT, `TWl … v0 oC oB oL …` as in S2-1, and the exits CONTINUATIONS:
- **Hfail**: for every P with Out = P and Ok = false, the triple at block 55 with retval 8 and the heap holding P;
- **Hok**: for every P with Out = P ++ [0], Ok = true and |P| = t, the triple at block 46 with the heap holding P.
- The four exit blocks become lemmas `w21`, `w32`, `w43`, `w45`, each one block stepped into its continuation.

## The objects
- **`tools/mk_cares_whole_s2.py --v2`**, a new mode of S2-1's generator. Its default output is unchanged: regenerated, both S2-1
  files `cmp` 0.
  - It cuts v16 and o4V from GreenCaresFixedCvJV2.lean.
  - It applies 11 EXACT edits, each refused unless the writer's text occurs exactly once:
    - the calls to c8V, c19V and v16;
    - the four exits v17, v6, v28, v30;
    - the two names;
    - Hfail into v16, and Hfail with Hok into o4V.
  - It then applies the counted pattern edits:

    | edit | count |
    |---|---|
    | TFjV→TWl | 3 |
    | unfold | 4 |
    | goFj | 7 |
    | vrun | 7 |
    | jFj | 3 |
    | q0→call | 5 |
    | Lq→Lc | 3 |
    | K in `t ≤ m` | 1 |
    | K in the room | 1 |
    | lemma names in prose | 7 |

  - It refuses a residual writer token (q0, Lq, TFjV, goFj, jFj, FatFj, vrunVJ, retC, v6, v16, v17, v28, v30, c8V, c19V, o4V)
    and any added name the source binds.
- **`Brownfield/GreenCaresWholeJV2.lean`** holds w21, w32, w43, w45, v31W, o19W and six `#print axioms` lines.
- **`Brownfield/GreenCaresWholeJV2Red.lean`** (`--red`) holds the four exit lemmas three times:
  - `_g`, unchanged;
  - `_8`: w21 and w32 continue at 55 with retval 0, not 8 (their w43_8 and w45_8 are unchanged);
  - `_46`: w43 and w45 continue at block 47, not 46 (their w21_46 and w32_46 are unchanged).
- `open_census.py` on the dry outputs: 0 findings.

## Predictions
| id | prediction |
|---|---|
| WS22-1 | Both generated files equal a fresh regeneration (`cmp` 0 each), and the S2-1 files still do. |
| WS22-2 | bf-706, `PRIO=P2 ./logged-build.sh bf-706 Brownfield.GreenCaresWholeJV2`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All six theorems print axioms within the standard three, with no `sorryAx`. No `set_option` was added. |
| WS22-3 | **The continuations close by `rfl` where the writer's exits did.** Every `subst` the writer makes before an exit (Out := P, Ok := false or true) leaves Hfail's and Hok's premises `rfl`-closable, and Hok's `|P| = t` is discharged by the same hypothesis the writer passed to v28/v30 (hWt, hP). If WS22-2 fails, its first error is at one of the 7 edited call sites, never inside text the port left alone. |
| WS22-4 | **The red file.** bf-707, `PRIO=P2 ./logged-build.sh bf-707 Brownfield.GreenCaresWholeJV2Red`, ends with `saltbuild EXIT≠0` and exactly 4 errors, ONE each in w21_8, w32_8, w43_46 and w45_46, each at its `exact jWj H` line. The eight others carry 0: the four `_g` twins, w43_8, w45_8, w21_46 and w32_46. |
| WS22-5 | 2 logs (bf-706, bf-707). S2 then stands at 5 logs, inside its priced 2–6. |
| WS22-6 | `git diff --name-only --diff-filter=MDR <pin>..<last object commit>` lists 0 files: no file is edited after the pin until the last object commit. The pin commit's OWN modified files (`git show --name-status <pin>`, status M) are exactly one, `brownfield/tools/mk_cares_whole_s2.py`; its other files are added. |

## What would show the design wrong
- A writer `subst` that eliminates the WRONG side, so that a continuation's premise is not `rfl`. Then the continuation's
  statement must flip its equation, and S2-2's statement changes.
- o19W green while a `_g` twin is red. Then the red file's construction, not the port, is at fault.
