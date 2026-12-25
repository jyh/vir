# DESIGN — STATUS-vir row 592: sum_copy's local buffer through the x86 edge (the allocator, step 1)

Written 2026-12-02 by the 133rd vir head on local branch `brownfield-layer`, after SURVEY-S2B-FIFTH chose sum_copy, allocator
first. **A design, read before any Lean; nothing here is a prediction.** Every fact below was measured by script or by `grep -c`
beside a positive control, and no build was run.

## 1. What sum_copy's cap-var term is (T at HEAD, `--layer --no-default --cap-var`; tools/block_map.py, rc 0)
- Γ₀ = [CAP_src]. Seven blocks. SUMMARY: 2 loads, 1 store, 14 `.m`, 0 `.prim .not` conditions.
- **The alloc is in block 0 (entry), once:** `letOp cap_buf alloc [16]`. No jump targets tag 0. Every jump goes to tags 1–6. So
  Addendum 7's third "what would show it wrong" clause (an alloc inside a loop) does not fire.
- **The free is in the exit block (6), then `ret x.3`:** nothing follows it but the return (`after_free`'s shape).
- **The buf cap travels in state slot 6, like src's in slot 5.** Every memory op takes it through a `letE cv := x.6`, so the
  cap-var discipline holds for it.
- **One new obstacle: slot 6 changes type.** The entry jump puts `(0,)`, an INT, in slot 6. Block 0 then jumps with `cap_buf`,
  a CAP, in the same slot. TypingB is a simple typing: the dispatcher's state type is fixed, so no slot type admits both. Addendum
  7 did not foresee this.

## 2. What the compiler does with alloc and free today
Counts by `grep -c` over compiler/VIRC, with `letOp`/`load` as the controls:

| file | alloc | free | letOp | load |
|---|---|---|---|---|
| Lower | 0 | 0 | 1 | 0 |
| Lower2 | 0 | 0 | 4 | 6 |
| IR | 0 | 0 | 2 | 0 |
| IRSem | 0 | 0 | 1 | 0 |
| Word | 0 | 0 | 0 | 2 |
| Layout | 0 | 0 | 0 | 0 |
| Sim2 | 1 | 1 | 29 | 20 |
| S2 | 1 | 1 | 0 | 0 |

- `Tm.ok2` is false on alloc and free (Fragment2.lean:32–33). Sim2 and NoOvf dismiss both cases by `simp [Tm.ok2] at hok`.
- **There is no IR op, no lowering and no word semantics for either.** TypingB has rules for both (TypingB.lean:61, :67), but
  nothing downstream does.
- So Addendum 7's route ("a word-level bump pointer … S3-B: one new operation") means more than one new case. It needs a B copy
  of the lowering (Lower2), of the IR and its semantics, of Sim2's simulation, and of S3's lowering and proof, each with new
  cases. All of these are frozen O95 objects, copied into the brownfield tree as the thin B chain was (row 578: 60 of 135
  declarations).

## 3. Two routes
**(A) The bump allocator (Addendum 7 as written).**
- Steps: ok2B; a B copy of IR, IRSem, Lower2 and Sim2 with an alloc op (a word bump) and a free op (a no-op word); S3-B's lowering
  and proof case; and a fix for slot 6 (T types the placeholder as a cap, or TypingB gains a sum slot).
- Price: Addendum 7's 35–90 builds is a floor now, since §2 shows the copies it did not count.
- What it buys: any constant-size alloc anywhere the first subset allows, with L2's allocator mirrored in words.

**(B) The frame as a region (recommended).**
- An LLVM `alloca` is a slot in the callee's stack frame: x86 has no allocator call for it. So T gains `--frame-cap`. Each
  entry-block array (`info['arrays']`; sum_copy: `('buf', 16)`) becomes a Γ₀ cap variable `CAP_buf` that the caller provides.
  Its entry slot holds that variable from the first jump, so slot 6 is a cap throughout and the type obstacle is gone. Its
  `free` is dropped, as a frame is popped at return and not freed.
- The term then has no alloc and no free. It is a memory-free-of-alloc program with two caps (strlcpy's shape), and it goes
  through the existing x86 edge UNCHANGED: TypedS, SrcRS/SrcRN, G (`S3.B.G.compile_x86_noovf`) and `#stmt_id`. **No compiler
  or IR copy is needed.**
- Its L2 side: sum_copy's green triple (Green/GreenStep) is re-proved over the frame term by the cv_port template. The
  postcondition changes in one place: the frame region's cells are some bytes (written by the loop), where today buf is freed.
  Safety needs no initial contents, since GreenP proves sum_copy reads no buf cell it has not written.
- Price, by SURVEY-S2B-FIFTH §3: T's mode (Python, red first, no build), then the five-stage chain at 10–17 builds.
- **What it does NOT buy, a limit to state wherever the result is claimed:**
  - the proved x86 code takes its buffer as a caller-provided region. It does not carve the buffer from rsp itself;
  - heap allocation (malloc) is not covered;
  - the link between T's alloc term and its frame term is T's, and T is trusted (12-04 page §3 item 1). An L2 theorem relating
    the two (the alloc run refines the frame run, given a fresh disjoint frame) would remove that one trust step. It is
    optional, and comes after.

## 4. Recommendation and order (B), as a branch: internal and reversible
1. **T `--frame-cap`**, red first. Its pinned acceptance:
   - the selftest arm A23: sum_copy's frame term has 0 alloc and 0 free, Γ₀ = [CAP_src, CAP_buf], and slot 6 is a cap at every
     jump;
   - T's interpreter computes sum_copy's sum on a fresh frame for the run_diff inputs;
   - a mutant that keeps the free reds A23;
   - the default and `--cap-var` outputs are byte-unchanged on all 21 files.
2. **sum_copy stage 0a** (row 593): TL_sum_copy_fcv, a probe of wfB, fnOk and ok2 by `decide`, pinned.
3. Stages 0b–4 by the template, each pinned before its first build.
4. Optional, last: the L2 theorem relating the alloc term to the frame term.

Route (A) stays priced and unbuilt. It is the route for a program whose allocation is not a stack slot.

## What would show this design wrong
- a first-subset program whose entry-block alloc has a size that is not a constant (the frame then has no fixed length);
- sum_copy's green proof needing buf's initial contents (GreenP says it does not);
- the x86 edge needing a cap to be a caller parameter in some way a frame region is not (G takes every Γ₀ cap through EnvRel's
  lookup, as strlcpy's two do).
