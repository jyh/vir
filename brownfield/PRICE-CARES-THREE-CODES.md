# PRICE-CARES-THREE-CODES: one program with the count and BOTH name writers of c-ares 1.11.0, counted on the texts and priced before any Lean (row 1145)

Written 2026-12-22 by the 357th vir head. **A count on texts and a price: no Lean was written or run for this page.** Every statement below about a theorem that does not exist is a plan, and the first build can refute it. The codes are the two passes of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016), as this layer compiles them.

## The question

Rows 1143 and 1144 gave TWO images: the count with the writer compiled without checks (`imgU`), and the count with the writer compiled with checks (`imgC`). There are two because both writers stand at the same base, 0x200000000000 (`Brownfield.S2BRan.base`, RanUp.lean), which is where s4/ ran them. One program with all three codes needs one writer at a third base. This page counts which of that writer's texts take the base as a parameter and which name the constant, and prices the move.

## The count

`tools/base_census.py . OUTDIR`, run in brownfield/ on the tree of this page's commit, twice with the same bytes; the first 16 hex digits of the SHA-256 of what it prints are f5683f0d557bac52. It reads the 233 files of `Brownfield.*` that the six two-pass files import (31 imports outside are not read), finds 2,642 declarations, and follows names from the 85 declarations of TwoPass, TwoPassCode, TwoPassCodeAt, TwoPassFrame, TwoPassImage and TwoPassImageOnly: 709 declarations are reached.

**Its limits.** Names are resolved from the text (the namespace, the `open` lines), not by Lean: a name made by a macro and a structure's field are not declarations to it; a local name that is spelled as a declaration is read as that declaration, except `base`; it counted 0 tokens with two readings and 0 `open` lines of a form it does not handle. Two controls are asserted at each run (the eight anchor names are found; the base's own definition holds the literal). Nobody but its author has read the script.

Of the 709:

| | declarations |
|---|---|
| write the literal 0x200000000000 | 20 (31 occurrences) |
| name the constant `base` | 12 |
| either | 28 |
| take a binder called `base` | 21 |

The 21 that take the base as a binder are the layer underneath: the compile theorems (`compile_x86_mem`, `compile_x86_checked_mem`, `compile_x86_checked_fault`, `compile_x86_short`, `lift3`, `lift3u`, `s3_refines_from_s2`, `s3_refines_from_s2B`), the count's six x86 theorems, the writer's `wvc_done`, `wvc_fault` (X86EvChk.lean) and `wvu_short`, and four more (`blind_x86`, `stepU`, `sim_storeU`, `sim_loadU`). The script reads the binder's name and not what it is the base of; for the count's six and for `wvc_done` and `wvc_fault` the call sites were read (`(base := baseK)` in RanKv.lean, `(base := base)` in RanEvc.lean). **In the theorems that the run theorems apply, the place of the code is an argument.** The constant enters where a program is given its place.

The writer with checks (`S2BRanE.PR`) is reached by 40 declarations: 21 reach it and not the writer without checks, 19 reach both. For the four things row 1145 names:

| | takes the base | names the constant | writes the literal |
|---|---|---|---|
| the program and its context (`PR`, `CR`, RanEvc.lean 26 and 27) | no | yes | no |
| the size bound (`size_bound`, `bytesR_le`; `size_bound30`, `bytesR_le30`) | no | no: through `CR` only | no |
| `hcanonR`, the stub's return point `stubR` | no | yes | `hcanonR` once |
| the range theorem (`PR_range`, TwoPassCode.lean 111) | no | yes | three times |
| the machine at the call (`Called`, RanUp.lean 183) | no | no | once: its field `rip`, one of fourteen |
| the run theorem (`wvc_ran`, RanEvc.lean 164 to 253) | no | yes: `(base := base)` twice, to `wvc_done` and `wvc_fault`, and `h.rip` twice | no |
| the pair (`wv_overflow_pair`, 20 lines) and `wv_own_size` | no | no: through `wvc_ran` and `wvu_ran` | no |
| the caller's moves (`glueC`, TwoPass.lean 126) | no | no | once: `rip` |

`Called` is reached by 16 declarations. Three of them reach no program: `heldR` and `callR` take it and do not read its field `rip` (`callR` gives the call in the compile theorems' form, a record of twelve fields, from the other thirteen; `.rip` occurs in neither proof), and `glue_called` builds it.

The rest of the 21 are the statements at the base: `PR_at_base`, `PR_under_base`, `PR_at_base_closed` and one `example` (TwoPassCodeAt.lean), and the image's `imgC`, `count_in_imgC`, `writer_in_imgC`, `imgC_at`, `imgC_only` and two `example`s.

## The pattern exists

RanKv.lean (row 1135) is this move, done once: the count at a base of its own (`baseK`), with a copy of the code premises, its own structure for the machine at the call (`CalledK`, with `rip` at its base), its own run theorem, and `calledK_of`, which turns the writer's machine at its call into the count's by setting `rip`. It was green at its first build.

## The plan, if the row were taken

No file that is there is edited; the writer without checks stays where s4/ ran it.

1. **The writer with checks at a base b** (a new file, cut by a script from RanEvc.lean 26 to 50 and TwoPassCode.lean's three declarations): `CRb`, `PRb`, the size bound, `hcanon`, the stub, the range theorem, the first instruction at b. As a parameter b, with the premise that `hcanonR`'s arithmetic needs; `PRb ilen base = PR ilen` should then hold by `rfl`, which ties the copy to the program that ran. **Not known without a build:** whether the size bound still evaluates in the kernel with b free (it does with the table of lengths free). If it does not: a second constant, as the count has.
2. **The run at b**: `wvc_ran`'s 90 lines with the two named arguments and the two uses of `h.rip` changed, and the machine at the call given as a structure with `rip = b` and a lemma to `Called` of the machine with `rip` set back (the reverse of `calledK_of`), so that `heldR` and `callR` are used unchanged. **The risk** is the tree's known one: a copy of a long proof that stood near its limit of heartbeats has timed out before (the copy is profiled first).
3. **The pair and the two passes**: `wv_overflow_pair` and `wv_own_size` with the checked half at b (the two machines at the writers' calls then differ in `rip`), `glueC` with `rip` as an argument (its seven lemmas on memory serve unchanged), `two_pass_frame`'s statement cut again.
4. **The image of three**: the count's list, then the two writers'; three containments, the image holds nothing else, and ONE theorem in place of row 1143's two; closed on `cpu2`.

**The place of b.** The three bounds are "at most 2^30 above the base", with the end counted in. The count stands 2^31 above the writers and the data begins 2^32 above them, so a third code in the gap at a multiple of 2^30 meets a neighbour's bound in one address; either a base that is not on that grid, or one far from all of it (the model keeps code outside memory, so nothing but the canonical limit and the three ranges asks anything of b).

**The price: 8 to 11 Lean runs, reds counted** (step 1: 2, and 1 more if the kernel needs the constant; step 2: 2, and 1 more for the heartbeats; step 3: 2 to 3; step 4: 2). Rows 1143 and 1144 together spent 4.

## What it would NOT give

- **Not a program that anyone builds.** The two writers are the SAME function of the library compiled two ways. A build of the library holds the count and one writer: that is `imgU`, and with checks `imgC`. An image with both writers is a figure of this comparison, not of c-ares.
- **Not s4/'s program.** `wvc_prog` (RanEvc.lean 323) says that the program s4/EmitCares.lean prints as `chk` is `PR` at the base where it ran. A writer at b is a program of which no byte has run on a processor, as the count is now.
- **Nothing new about the runs**, and the caller's moves stay a function in Lean (row 1146 prices that).

## Is it worth a row?

**My reading: no.** The sentence that the image closes ("each run is of its own `Program`") is closed by rows 1143 and 1144 in the form that matches what is built: one image per compilation. Eight to eleven runs would buy an object that models nothing.

What the count does show, and what could be a row of its own if it is wanted: **steps 1 and 2 alone are a statement about relocation** (for every base b under the premise, the writer compiled with checks at b runs as `wvc_ran` says, and at `base` it is the program that ran), at 4 to 6 runs. It would say in a theorem what the table above says by a count: the place of the code is not a premise of the result. It is not queued by this page.
