# PREDICTIONS-CHAIN-LOGS-927 — STATUS-vir row 927: chain_logs `--tiers`, the tiered reading CENSUS-CHAIN-FORMS-925 decided
Pinned BEFORE tools/chain_logs.py is edited or any tiered reading of it runs. No Lean. The figures below are the census's
(object-NEXT887/row925/census-925.out at 26 chains, object-NEXT887/row926/red/census-925.out at 31), read by forms_925's own
copy of the rule; this row ports that rule into the tool and predicts that the port reads what the census read.

## The change, declared at the pin
- `--tiers T`, T a comma list of `next` and `add` (each once): a log goes to the EARLIEST stage citing it in a tier-1 piece;
  only a log no tier-1 piece of its chain cites goes to the earliest tier-2 citer. Tier 2: `next` = a `**Next…` label to the
  line's end, a line opening `Next:`, a section under a `# Next` heading; `add` = a section under a heading naming an
  addendum, a paragraph opening `**Addendum`/`**Add.`, an inline `*(Addendum …)*` note (forms_925's `pieces`, ported VERBATIM
  with its six patterns; its mutant hook is not ported).
- ONE assignment rule for both readings: `attribute` reads each stage's files as today, or under `tiers` as two citation sets
  per stage (tier 1, and tier 2 alone), and runs its existing loop over the stages TWICE in that order (all tier-1 sets, then
  all tier-2 sets), a hit at position i owning for stage i mod S. The span check reads tier 1 and tier 2 together. So every
  existing mutant anchor (row916 M4-M6, row918 M11, row924 M1-M2) stays ONE text in the file and mutates both readings alike.
- A tiered report is the default report's lines, read under the tiers, followed by a TIERS block: the rule, one `TIER-2 ONLY`
  line per chain that has such logs, a total line, and the forms NOT read. The default report is unchanged to the byte.
- Arguments: `--chains K` and `--tiers T` in either order; any other argument, a repeated flag, a missing value, a tier
  outside {next, add} or a repeated tier is REFUSED (rc 5): today an unknown argument runs the default and exits 0 (the map's
  false zero 8). `--help` prints the usage and exits 0.
- **SLASH (decided here): a printed LIMIT, not built.** The census: 3 lines, all logs, inert under the tiers (R234 = R34), and
  alone its one move (bf-059 into stage A, land's own TypedLand build) is wrong. **COMMA stays a LIMIT**: no fresh pin admits
  the `508r` suffix. Both are printed in the TIERS block and the usage text.
- **The selftest keeps five arms (a departure from the queue row's "a new arm", declared):** five stored scores read the
  selftest's line by exact text, `SELFTEST PASS: 5 of 5 arms` (score_921:112, score_922:105, score_923:93, score_924:111,
  score_926:132), so a sixth arm would turn five recorded HOLDs FALSE at regeneration. Row 924's precedent: new clauses inside
  existing arms. **L2** gains: on every declared chain file, the pieces cite exactly what the whole text cites (a refusal
  compared by its message). **L4** gains: S4's three-stage plant (numbers 941..945, which have logs) reads 3·2·0 at the
  default, 2·3·0 under add, 3·1·1 under next, 2·2·1 under next,add; and on every declared chain, under each of the three tier
  sets, the attributed logs, UNCITED and ABSENT equal the default's (a refusal compared by its message).

## ⚠️ What is NOT blind here (declared)
Read before this pin: tools/chain_logs.py whole; forms_925.py whole; CENSUS-CHAIN-FORMS-925 whole; both census outputs'
R3/R4/R34 summary lines and their R34 blocks; row926/chain-logs-926.out's three adler stage lines; every run script
(run_916, 918, 920-926); the mutant runners' anchors. NOT run before this pin: no tiered report of any kind (forms_925's
`report_under` under a tier has never printed; the census printed attribute_r's figures, not the report text).

## Predictions
| id | prediction |
|---|---|
| TL1 | `chain_logs --selftest` prints exactly one line, `SELFTEST PASS: 5 of 5 arms` |
| TL2 | the tool's `pieces` source equals forms_925's byte for byte, and its HEADING, ADD_WORDS, NEXT_HEAD, BOLD_ADD, INLINE_ADD, NEXT_LABEL patterns equal forms_925's |
| TL3 | for T in {next, add, next,add} and K in {26, 31}, `--chains K --tiers T` prints forms_925's `report_under(T, K)` byte for byte, then the TIERS block, then nothing (6 of 6) |
| TL4 | `--chains 26 --tiers next,add` against `--chains 26`: before the TIERS block, the same line count and **exactly 11 lines differ**, all stage lines: chain 18 sudo D6 plain (0b 4→3, 2 1→2), chain 24 the probes (stage A 4→2, land 5→4, u32_add concrete 14→16, autoImplicit off 0→1), chain 25 sudo p1 (0b 5→3, 1 0→1, 2 1→2, 4 4→2, item 5 at x86 0→2); no `== `, UNCITED, ABSENT, OWNED BY or WIDE line moves |
| TL5 | `--chains 31 --tiers next,add` against the stored row926/chain-logs-926.out: **exactly 14 lines differ**, TL4's 11 and chain 28 adler32_z's three: safety triple 12→11 `93..103`, value 1, len 1 6→6 `105..110`, value 3 2→3 `115..117` |
| TL6 | chains whose stage lines move, at K = 26 / 31: next 1 / 1 (sudo p1), add 2 / 3, next,add 3 / 4, the census's R3, R4, R34 counts |
| TL7 | the TIERS block's TIER-2 ONLY lines, under add and under next,add at both K: c-ares whole `696..698, 722..725, 728..735, 738..740, 742..744`, sudo B1 `691..695`, sudo set_cmnd W twin `898..903`, crc32 S2B and its infrastructure `221, 224..225`, the probes through the proved compiler `61`; total 36 logs in 5 chains. Under next: no such line, total 0 logs in 0 chains |
| TL8 | REFUSED, rc 5, exactly one output line opening `REFUSED:`, for each of `--tiers slash`, `--tiers comma`, `--tiers next,next`, `--tiers` (no value), `--tier next`; `--help` exits 0 and prints the usage; `--tiers next,add --chains 26` is byte-identical to `--chains 26 --tiers next,add` |
| TL9 | every stored run regenerates: run_916, run_918, run_920 … run_926 (9 scripts), each into a fresh OUT, write only files their stored directory holds, every one byte-identical to it, and print the stored final `rc 0` line |
| TL10 | three mutants through row916_mutants.run (object-NEXT887/row927/row927_mutants.py): T1 every citation tier 1 → red exactly L4; T2 tier 2 dropped (an exclusion) → red exactly L4; T3 addendum-section pieces lost → red exactly L2 and L4. Every older mutant's anchor still occurs once |

## LIMITS
The tiered reading is opt-in; no stored run passes it. Only `bf-`-anchored shapes are read. A tier is a reading of where a log
is cited, not a provenance record, and this row does not decide which reading is right: it ports the census's rule and checks
that the port reads what the census read. The mid-line `Next:` labels the detector misses (UPJ-2:25, VJ-2:28) stay missed: the
census found they move nothing.
