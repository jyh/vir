# PREDICTIONS — STATUS-vir row 816: T's opt-in `--in-tag K` (PRICE-SUDO-SETCMND-B §3, IN-TAG) and sudo's W twin

Pinned 2026-12-06 by the 195th vir head on local branch `brownfield-layer`, BEFORE the selftest arm or any change to
tools/llvm2s1.py (T at 9bd18f58, unchanged since) and before extract.py's new mode. The two fixtures under probes/intag/ are
written and compiled; the unchanged T rejects both (§Fixtures). The helm's word @130,049,419: (A) IN-TAG is not the Captain's
object fork; its CONDITION binds every result below: a statement of a result on set_cmnd names, in the same sentence, that the
caller's pointer array holds TAGS, not addresses (at x86 too), so the program verified is not byte-for-byte sudo's caller.

## Two decisions, taken here (internal, reversible; posted with the result)
1. **The libc calls go by the W TWIN, not by T rules.** PRICE-SUDO-SETCMND-B §2 says T has "the `strlen` rule (the c-ares
   whole's G8)". **That is false:** T has no call rule but malloc/free (`grep -n strlen tools/llvm2s1.py`: 0 lines). The c-ares
   whole ran on the W twin `object-CARES/cares_create_query_w.c`, whose libc calls are source loops (W4 `strlen`, W5, W6), and
   sudo's narrowed files already take `isspace` as D4's C-locale macro. So T gains ONE rule, `--in-tag`, and a new
   `extract.py --w` writes `unescape_w.c` and `unescape_fixed_w.c` beside the verbatim files under D1-D3, D4, and
   **D7** `size += strlen(*av) + 1;` becomes `{ size_t d7 = 0; while ((*av)[d7]) d7++; size += d7 + 1; }   /* D7: strlen(*av) */`.
   The verbatim files are not touched. Row 816's "isspace rule in T" is replaced by D4 (already declared).
2. **The dispatch is at the DEREFERENCE, not at the store.** The page's §3 put the K-way dispatch at `from = *av`, putting a
   cap in the `from` slot. But sudo stores `from = *av` BEFORE its NULL test (IR line 78, then 79), so a dispatch at the store
   must give NULL some cap, and a later NULL dereference would read a real region. Here a tagged slot holds its TAG (an Int
   state component) and its offset; every load through a tagged pointer is `letE (ite (t = 1) (load CAP_s1 o) (ite … (load
   CAP_s1 −1))) v rest`: tag j in 1..K reads region s_j, and tag 0 (NULL) or past K faults by a load at −1 (poison_join's
   form; no FAULT constant). The state stays Int; no cap-valued slot is added.

## The change (the object)
- `translate(…, intag=0)`; CLI `--in-tag K`. Off (0) by default: every other output unchanged.
- Under intag: a `load ptr` from DATA (a region cell, not a slot) gives a tagged pointer (tag = the loaded Int, offset 0),
  and the region's element type is `ptr`; a GEP with element type `ptr` scales by one cell; a GEP of a tagged pointer moves
  its offset; `icmp eq|ne ptr t, null` at offset 0 is `t = 0` (a REAL test, not C2's assumption); a ptr slot whose base
  store is a tagged pointer is a TAGGED slot (layout kind `tag`, last); an `iN` load through a tagged pointer is the K-way
  dispatch above; a moving tagged slot's `--movechk` probe is the dispatch at o' − 1. REFUSED: a store through a tagged
  pointer, its ptrtoint, its `ret`, its use as a value, a GEP of a GEP on it, a null compare at a nonzero offset.
- The K caller strings are regions `s1 … sK` (Γ₀ caps `CAP_s1 … CAP_sK` under `--cap-var`; trailing arguments otherwise);
  a name clash with the function's names is refused. `info['intag']` = {K, tagged slots, tag-cell regions}; the Lean header
  carries an IN-TAG line stating the deviation in the helm's words.
- Selftest arm **A31**, written and run RED on the unchanged T first. Expected values from the NATIVE binary (A13's form):
  `probes/intag/it_native.c` (an ASan -O0 driver) runs `it_walk` and `it_index` on each row of `probes/intag/cases.txt`
  and writes `probes/intag/it.native.txt`; the arm reads that file, never a typed value. Rows with a tag past K have no
  native counterpart (the model's closed world of K strings) and are T-only rows: expected FAULT by this design.

## Fixtures (probes/intag/, compiled by probes/sudo/CMD.txt's O0 command; 0 home paths)
- `it_walk.c`: `for (; (from = *av); av++) while (*from) { n++; from++; }`, sudo's copy-loop shape (from stored before its
  NULL test, a ptr GEP `av++`). Unchanged T: `REJECTED … ptr slot from holds 1, which is not a region base`.
- `it_index.c`: `return av[0][k];` (D7's read). Unchanged T: `REJECTED … gep form: %arrayidx = getelementptr inbounds ptr …`.

## Predictions
| id | prediction |
|---|---|
| IT1 | **A31 RED on T at 9bd18f58** (it calls `translate(…, intag=2)`, which that T does not take), GREEN after; every other arm passes before and after (`0 arms failed` after). |
| IT2 | A31 GREEN after, in modes {}, {layer, capvar}, {layer, nodefault, capvar}, and the last with the hardened three (movechk_join, poison_join, movechk_formed): (a) without intag the new T rejects both fixtures with the old messages; (b) on every native row, T's interpreter returns the native value, or faults by `load index fault` where native ASan reports; (c) the T-only rows (a tag past K) fault by `load index fault`; (d) `info['intag']` names K = 2, it_walk's tagged slot `from` (it_index: none) and the tag region `av`; the Lean text carries the IN-TAG line and, under capvar, Γ₀ holds CAP_s1 and CAP_s2; (e) the chain-mode term contains no FAULT. |
| IT3 | Four mutants of the new rule, each red at A31 and at no other arm: M1 the dispatch's else reads (CAP_s1, o) instead of (CAP_s1, −1); M2 tag j reads region s_(K+1−j); M3 the null compare's sense inverted; M4 a store into a tagged slot leaves its tag unchanged. |
| IT4 | `tools/t_unchanged.py` (T at 9bd18f58 vs the new T, every object and probe `.ll`, all 2^6 existing modes): **0 differences**; its control `--new-kw intag=True` makes at least one run differ. |
| IT5 | `extract.py --w`: writes the two W files, each anchor read once; the verbatim unescape.c and unescape_fixed.c are byte-unchanged (cmp); both W files compile by CMD.txt's command. |
| IT6 | **T's verdict on both W files** at `--layer --no-default --cap-var --heap-cap --out-tag --gep-chain --in-tag 2`, with and without the hardened three (8 runs per file): **REJECTED in all 16, at the return block's `ret ptr`, "a pointer used as a value"**: the function returns a HEAP pointer (or NULL), and G7's rule (llvm2s1.py:1046) takes a returned pointer into a PARAMETER region only. Read from T's source, not run. |
| IT7 | Budget: 0 logs (Python only). No file that existed before this pin is modified except tools/llvm2s1.py and object-SUDO/extract.py (+ CMD.txt's notes). |

## What would show this file wrong
A31 green on the unchanged T (the arm cannot fail); a native row where T's value differs; a mutant that survives A31; any
t_unchanged difference; IT6 wrong in either direction: T accepting a W file (then IT6's reading of G7 was wrong), or T
refusing earlier than the return (then this pin under-read the function, as the price page did: name the construct). If
IT6 holds, the price page under-read the function too: its WRONG IF ("T's next refusal after `--in-tag` is not isspace or
the sizing loop's strlen(*av)") FIRES, and the next rule is a RET-TAG (B-narrow's tag for a returned heap pointer).
