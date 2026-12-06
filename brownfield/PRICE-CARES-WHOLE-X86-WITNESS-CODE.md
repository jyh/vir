# PRICE-CARES-WHOLE-X86-WITNESS-CODE — STATUS-vir row 802: a METHOD for the whole's x86 code facts, priced (no Lean)

Written 2026-12-06 by the 192nd vir head on local branch `brownfield-layer`, after row 801 (the whole at x86 with its output,
RESULTS-CARES-WHOLE-X86-X2; ARM B, RESULTS-CARES-WHOLE-X86-S3C2B-ARMB). Nothing here is a prediction. A row that takes this method
pins its own PREDICTIONS file before its first Lean.

## The question
`cares_whole_x86j_value` and `cares_whole_x86j_out` take the x86 code facts as hypotheses:
- `hbytes`: `S3.bytes C (S3.allCode C tbl main) < 2 ^ 64`;
- `hNm`, `hNt`: `S3.needW` of main, and of each table body, ≤ `Ly.bufN`;
- `hcanon`: every code address is canonical;
- `hstub`: the stub's return point.

Every closed witness so far (X86WitAdj and its siblings, e.g. adler's `bytesAdj_eq … = 973681 := by decide +kernel` under
`maxHeartbeats 4000000`) discharges them by EVALUATING the flat instruction list in the kernel, and `hcanon` from that count's
`< 2 ^ 40`. The whole's list is 1,534,504 instructions and 23,001,894 bytes (RESULTS-CARES-WHOLE-X86-SIZE), 23.6× the largest
count that closed. The generic byte sum, a right fold, exceeded the interpreter's stack on it (bf-767, 1,290,362 frames).

## What the lowering already gives (read at vir master e1ec2dc; s3/S3)
- **`gsz C : WCode → Nat` (Lower3.lean:483) is a STRUCTURAL code size.** It recurses over the word program's TREE: `ret`,
  `letE`, `load`, `store`, `app`, `ite`, `case` and `mop` each add the bytes of their own short emitted pieces (an operand's
  `evalTo`, a check, the stack room) to their children's `gsz`. An `app` adds `dsz C (wid x) C.tblLen 0`, the dispatch's size.
- **`bytes_gen : bytes C (gen C pc c) = gsz C c`** (Lower3.lean:505), with `bytes_append`, `bytes_flatMap`, `bytes_dispatch`,
  `bytes_prependLoop`: the flat count equals the structural one, at any address, PROVED.
- `allCode C tbl main` (Lower3.lean:436) is the entry stub, three exit codes, `gen C _ main`, then each table body's `gen`.
- **`needW : WCode → Nat`** (Need3.lean:11) is structural already: a `max` over the tree.
- `stubHead C` is three instructions, and the `callA` size is a constant 5, so `hstub` reads no program size.
- The walk is not over instructions. `okRun L tbl n s` (Brownfield/S2B/WRunOk.lean) steps the WORD machine (`stepW tbl`) from
  the main code, so its cost is the run's step count at the chosen input times each step's operand evaluation. **The 1.5M
  instructions never enter it.**

## Method S: the code facts by the structural size, never the flat list
| step | what | logs |
|---|---|---|
| S1 | GENERIC (names no program): `bytes_allCode : bytes C (allCode C tbl main) = K C + gsz C main + (tbl.map (gsz C ∘ Prod.snd)).sum`, with `K C` the stub and exit codes' fixed size. By `simp only [allCode, bytes_append, bytes_gen, bytes_flatMap, …]`; one red (a wrong K). | 1–2 |
| S2 | CONTROL on adler: `K + gsz … = 973681` by `decide +kernel` through S1 must agree with `bytesAdj_eq`. This also measures the structural route's kernel time against the flat one (X86WitAdj built in 46 s whole, bf-634). | 1 (a declared probe) |
| S3 | The whole: `bytes … < 2 ^ 40` via S1 and `decide +kernel` on the structural form; `hcanon` from it by adler's `asm_at_le` / `canonical_of_lt` (base0 = 0x400000); `hNm`, `hNt` by `decide +kernel` on `needW`; `hstub` as adler's. A probe first, then the record and a red. | 2–3 |
**Total 4–6 logs.** If S3's kernel evaluation of the whole does not finish (the term is 5.73× adler's typed term and the
lowering's output 23.4×), the fallback splits `gsz` of the dispatcher's `ite` by its equations into per-block sums, each block
its own `decide +kernel` (+2–4 logs).

### Why it should hold, and what is unmeasured
- **What gets evaluated.** `gsz` evaluates each node's short pieces (an operand's code is tens of instructions) and adds along
  the tree. The recursion depth is the tree's depth (a block's let chain and the dispatcher's 56 tests), not 1.5M, so the
  right-fold depth that broke bf-767 does not arise.
- **The total work is still about 1.5M `AI.size` calls.** Each is a constant, or `blen C.ilen o`. The kernel's time on that is
  UNMEASURED; S2's control measures it on adler first.
- **The context `C` must stay lazy.** `C = ctxOfU ilen tbl main base` also holds addresses (`C.body`, `mainAddr`, `C.fault`)
  that `gsz` never forces: `jccA`, `jmpA` and `callA` are fixed-size. The kernel's whnf is lazy in unprojected fields. That this
  holds for `ctxOfB`'s definition is READ, not measured.
- The interpreter evaluated the whole's lowering and its sizes in 6,457 ms by a stack-safe sum (bf-768). That is evidence the
  lowering itself is cheap to run. It is not evidence about the kernel.

## What a CLOSED witness needs beyond the code facts (not priced here; read from PRICE-BROWNFIELD-X86-WITNESS W1–W6)
- **A store and a layout with FOUR live regions** (name, call, bufp, buflenp), and `DriverCall` with nine argument words (five
  ints, four caps). Templates: X86WitEj (c-ares versions, several caps) and X86WitCrj/X86WitSvj (hardened, live regions). The
  whole also ALLOCATES the query buffer. How a witness's store and layout must hold an allocation is unread.
- **The source run's finish** (`run₂ N` and `run₂_steps`) over the typed whole. This is the largest risk.
  - The fix body is the 323 KB term: every jump re-substitutes it.
  - bf-790 showed an elaborator `rfl` on that term hangs (14 min), and the split design (peels plus a kernel-checked core)
    is the known remedy.
- **The main side's walk** (`okRun … = true` by `decide +kernel`) at the chosen input's word-step count. That count is
  unmeasured. An interpreter run of `stepW` (one probe) measures it before any pin.

## Recommendation (the seat's, an internal order)
1. Take **method S** as its own row (S1–S3, 4–6 logs, P2): the code facts are the only hypotheses whose satisfiability turns
   on the program's SIZE, which is what row 799 made unknown. S2's control comes before any claim about the whole.
2. Then price the rest of the closed witness: the four-region store and layout with the allocation, the source run, and the
   walk. Measure the walk's step count by interpreter first, and read X86WitEj's layout for the multi-cap pattern.
3. **Until a closed witness exists, the whole's x86 statements stand UNGROUNDED** (the census's word). What shows their
   hypotheses jointly satisfiable is, today, only an argument by shape:
   - the same theorem family has 24 closed witness definitions in 20 files (`git grep -cE '^def [A-Za-z0-9_]*closed'` over
     Brownfield/: adler, crc32, strlcpy, sum_copy, the unescapes, the c-ares versions and counts);
   - the whole's hypotheses differ from theirs only in the region count and in the code size, and method S addresses the second.
   That is an argument, not a witness, and the census will keep reading the whole UNGROUNDED until one exists.
