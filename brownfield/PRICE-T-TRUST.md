# STATUS-vir row 726: "T is trusted, not checked", PRICED again after six programs (no Lean)

Written 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`; T = tools/llvm2s1.py at 736ada1 (1,677 lines). The
question is the 12-04 page's §3 item 1 (seat brief 2026-11-28-vir-BROWNFIELD-12-04-PAGE.md): *a safety proof is only as good as
T, until T is checked in the safe direction against a semantics of LLVM IR, or hardened and tested hard.* Nothing here is a
prediction. The tally was gathered by a read-only agent with a file:line for every number; eight of its citations were re-read by
this head against the files (T-STRLCPY:24, SUDO-ITEM5:28, T-CRC32:34, CRC32-NATIVE:31, llvm2s1.py:1670, T-ADLER:30-33,
SPIKE:109-113, T-FRAMECAP:27-28), all as cited.

## 1. The tally: what T has been tested against
| program | T's term vs native (T's reference interpreter, the native -O0 binary) | mutants of T or its rule | cite |
|---|---|---|---|
| sum_copy (+ plants R1, R2) | 400/400 each, seed 20261128; under ASan R1's 88 and R2's 75 faults matched by ACCESS KIND | zext 331/400 differ; inverted poison 332/400; "read 0 out of bounds" SURVIVED the first, any-fault match, killed by kind (88, 75) | SPIKE:23-24, :88-89, :109-113 |
| sum_copy fix packet | 1,512 runs, native = model = T after fix F1 (first run: native 3 off, ASan malloc(0)) | fix mutant fires on both axes | SUMCOPY-SQUARE:58, :66-67 |
| integer probes | 0 of 57 runs over 11 probes, ASan + UBSan | ult→slt 3, nsw/nuw dropped 1, bool_xor 7 | T-LAYER:18, :27, :46, :60 |
| land/lor (i1 phi) | 0 of 69 runs over 13 probes; non-author probes 0 of 162 wrong | PASS-CONST SURVIVES, declared equivalent | T-PHI:24-25, :47, :50-56 |
| adler32_z | 403/403 (seed 20261201, edge inputs included); `--movechk` 403/403 | C1 35/400 agree; probe mutant 23/403 | T-ADLER:11, :46-47; T-MOVECHK:28 |
| strlcpy | 400/400; `--movechk` 400/400 | C5 mutant SURVIVED 400/400 (offset 0 hides it); fixture c5_mid kills it against C's value | T-STRLCPY:24, :28-32 |
| crc32_z | **NO T-vs-native run:** T vs a Python bitwise reference 252/252, join 252/252, cap-var 96/96 | table control 56/252; join mutant 16; cap-var-on 424/424 | T-CRC32:16, :34; CAPVAR:24 |
| sudo G6a/G7/G8 | 32 runs vs native under ASan, 0 DIFFER; the Lean-TEXT interpreter 32/32 | 3 one-line mutants each DIFFER on their fixtures; cross-control 52/52 | T-SUDO:31-32, :63-65 |
| sudo D6, item 5 | against a model: T 0 of 30,302 (A) and 0 of 20,202 (B); native 0 of 40,403 and 0 of 20,202 (T's axis skips A's 10,101 cases at D = 0) | fix mutant fires on all four axis/population pairs | SUDO-ITEM5:25, :28-29 |
| c-ares count/writer | 5,471 names, 191 ASan reports; T 0 of 5,471 disagreements | fix mutant FIRES | CARES-NATIVE:10-15 |
| c-ares cross-move | 10,942 cases; native 0 disagreements; non-movechk terms 0; movechk terms 570 each, by fault KIND only | rule mutant fires | T-CROSSMOVE:11, :16-18 |

T's own `--selftest`: 28 labels (A1–A24, A3b, A6b, A23b, A23c; llvm2s1.py:1209, labels :1220-1599). Its "N arms failed" line
counts failed CHECKS, not labels (`len(fails)`, :1670).

## 2. What T has been caught accepting (the safe-direction misses on record)
- **Adler F1:** `p += 20; p -= 19; return *p` on 16 bytes: T accepts it and reads cell 1, where the C is UB (T-ADLER:30-33).
  Taken as a PROOF obligation, not a T change: adler's theorem states that every moving-slot offset stays in [0, len]. Row 536's
  `--movechk` closes the shape when a moved pointer is STORED, but it is off by default (T-MOVECHK:8), and a pointer formed and never
  stored is not checked.
- **Sudo G7, first cut:** `ret_local`, a dangling pointer to a local array, accepted; selftest A8 caught it before the commit.
- **Frame-cap, first cut:** 1,440 runs over 27 files differed while the selftest stayed GREEN; the comparator's pinned count caught
  it (T-FRAMECAP:27-28).
- **Default mode:** reads of uninitialised cells return L2's zero fill (llvm2s1.py:1301-1302; SPIKE:47-48).
- Earlier zext defects named in the selftest's own comments (:1316-1319, :1328-1330), each now an arm.

## 3. What this establishes, and what it does not
- **It establishes agreement on sampled inputs**, the T-axis counts in §1 (the largest: sudo D6's 30,302 + 20,202, c-ares's 10,942
  and 5,471), with ASan matching faults by kind where the program can fault. Mutants show the comparisons CAN fail on the shapes they exercise; three mutants survived a first
  comparison (sum_copy's read-0, strlcpy's C5, PASS-CONST), each found and named.
- **It does not establish the safe direction.** A safety proof about T's term says the C is safe only if every C behaviour the
  term does not exhibit is one the C cannot have: T must map every UB to a fault or a rejection. Section 2 shows T accepting UB
  (F1) in its default mode, and zero-filling uninitialised reads. Sampling cannot show the absence of such shapes.
- **Two trusted links, not one:** the differentials run T's PYTHON reference interpreter; that the LEAN term means the same is
  checked only by the Lean-text interpreter on sudo's 32 runs (T-SUDO:63-65). crc32_z has no native comparison of T at all.
- **T's subset is small and closed by rejection:** no calls (malloc, libc), -O0 only, i1 phi only, widths 8/16/32/64, no GEP of a
  GEP, no pointer as a value, no cross-region pointer difference (the tally's section 4). Most C is refused; what is accepted is
  what the six programs needed.

## 4. One step toward checking T, priced
| option | what it buys | price |
|---|---|---|
| A. **Harden the default.** `--movechk` on by default; default mode REJECTS a read of a never-written cell (the zero fill becomes an opt-in) | closes both recorded accepted-UB shapes (F1, zero fill) for every future term; no new trust | T edit (an estimate: tens of lines) + 2 selftest arms; every stored term re-printed and diffed (`tools/t_unchanged.py`); every Lean file over a changed term rebuilt: 6–20 builds, mostly mechanical; a term that changes is a finding per program |
| B. **A second axis for the differential:** the same `.ll` run by an LLVM IR interpreter independent of both T and clang's backend | separates "T matches the IR" from "the IR matches the binary" | NOT AVAILABLE here: no `lli` on this box (measured: `command -v lli opt llvm-as` none; Apple clang 21 only); installing LLVM is a system install, outside a seat's venv licence |
| C. **Check T's output against an LLVM-IR semantics** (a Lean semantics of T's accepted subset, and a per-function translation-validation theorem: T's term refines the IR's run, every IR UB a term fault) | the safe direction, by theorem, per function T prints | a campaign: the subset is the shapes §3's last bullet bounds (an estimate, not a count); a semantics plus a simulation per shape is the scale of the S2-B/S3-B stages (Addendum 7: 50–135 builds); call it 60–150 builds, 1–3 seat-days; prior art Vellvm |

**Recommendation: A now, C as an objective-level choice.** A is the only step that removes a recorded safe-direction miss at a
price inside one head, and it shrinks C's eventual scope (no zero-fill rule to model). C is the real check and is a new campaign:
it belongs at council as an ask, not in this queue. B is blocked on a system install.

## What would show this price wrong
A recorded acceptance of UB that A does not close (then A's scope is wrong); a stored term that `--movechk`-by-default changes in
a way its theorem cannot absorb (then A's 6–20 is low); an LLVM interpreter already on the box (then B is open).

## ADDENDUM 1 — option A MEASURED before any branch (2026-12-05 10:39 PST, row 730's first step; no Lean)
Two read-only censuses over all 25 object .ll files (tools/harden_modes.sh over tools/t_modes.py; tools/harden_capvar.py):
- **Hardening loses no program.** In the proof chain's mode (layer, no-default) the hardened mode (poison + movechk) accepts
  exactly what the plain mode accepts: 20 ACCEPTED in both, 5 REJECTED in both; the same 20/5 split holds with `capvar` and with
  `framecap` (six modes, 0 files whose outcome moves). In T's plain default the split is 6/19, also unmoved.
  (logs/harden-modes-313d917.out, logs/harden-capvar-313d917.out; the capvar script counts any exception as a rejection, and its
  5 rejections are the t_modes rejections, by file.)
- **The default is not where the proofs live.** `translate()` defaults both flags off (llvm2s1.py:290), and the proof chain's
  tools pass their modes explicitly; 8 of the 38 `translate(` call lines in tools/ name neither flag (some set it on a
  continuation line). So flipping the default changes what a NEW user gets and what those few tools print, and changes no
  theorem: a proof is about the term it names.
- **A is therefore two steps, re-priced.** A1, flip the defaults (T, the CLI, the callers that rely on them, two selftest
  arms; `tools/t_unchanged.py` over the explicit modes must read 0 differences): about a head-hour, 0 builds, low value on its
  own. A2, the step with value: does the Lean chain accept a HARDENED term? Probe it on the smallest proved program
  (cares_size_fixed, 4 blocks) through the S2-B entry checks before any campaign; priced at its first read of how row 709 built
  those checks. **Recommendation: A2 first (row 730), A1 after it, only if A2 goes through.**

## ADDENDUM 2 — A2 MEASURED: the chain refuses a hardened term for ONE reason (2026-12-05 10:50 PST; 2 probe logs)
T's term for cares_size_fixed with row 722's flags plus `--poison` (the control re-print without `--poison` is byte-identical to
the stored TL file), spliced by script into attempts/HardenZvProbe.lean and HardenZvProbe2.lean. bf-470 and bf-471 (`saltbuild
EXIT=0` for the second; the first's 4 errors were its control line's unqualified name):

| term | `wfB 1` · `fnOk` · `ok2` · `wfB 0` | the S2-B checker (`checkT`, row 722's typing decision) |
|---|---|---|
| hardened (T's output) | true · true · true · false | **false** |
| plain (row 722's, control) | true · true · true · false | **true** |
| hardened, its ONE poison else-branch swapped for a typable `.ret` (diagnostic) | true · true · true · — | **true** |

**The only thing the checker refuses is poison's fault branch,** `.app (.const (.int 0)) (.const (.int 0))` (T's `FAULT`,
llvm2s1.py:82): the same untypable shape `--no-default` removed from the dispatcher for the chain (the 12-04 page's ⊢₂
obstacle). **Remedy, priced:** an opt-in `--poison-join`, row 558's statement form: `letE (ite (0 ≤ v ∧ v ≤ 255) (ret 0) (load
[cap, −1]; ret 0)) rest`: typable (both branches int), it FAULTS on a poisoned value (offset −1 is in no region), and it copies
no continuation. Off by default, so every committed term is unchanged (`tools/t_unchanged.py` must read 0 differences over the
existing modes). Cost: T at the poison sites, one selftest arm run red first, one Lean probe that T's own output types: about
2–3 logs. **Row 730 continues with that change (PREDICTIONS-T-POISONJOIN first).**

## ADDENDUM 3 — the price RE-TAKEN after option A (2026-12-05 11:33 PST; for the helm, who holds option C to O95's 12-12 review "with your price re-taken after A")
**What A delivered (rows 730, 733, 734, 736; every claim a scored RESULTS file):**
- T's opt-in `--poison-join` (RESULTS-T-POISONJOIN, 6/6): an unwritten i8 read FAULTS, in a form the S2-B chain types; the
  old T and the new agree on 4,096 runs over every recorded mode. Defaults stay off by decision (row 733), so every recorded command
  still reprints its stored term byte for byte; the usage text names the hardened mode for any new intake.
- One program carried end to end (row 734, RESULTS-HARDENED-ZV-0..5, 17 logs): c-ares 1.12.0's size function, hardened, proved
  through x86, witnessed at a real input (GROUNDED), and on its main side. The theorem differs from the plain one by ONE premise:
  every cell of the name's region is a byte. The in-range stage needs no cell premise.
- The steppers step the hardened statement (row 736, RESULTS-STEPJ): no per-read hand step in later programs.
**What it does NOT change:** T is still trusted. The two recorded safe-direction misses (§2): the zero fill is CLOSED for hardened
intakes; adler's F1 shape (a pointer moved out and back, never stored) is NOT, `--movechk` checks only stored moves. The
differentials remain samples (§3).
**Option C re-priced:** its scope SHRINKS by one rule. A semantics of T's accepted subset no longer has to model L2's zero fill for
hardened terms, and the hardened statement is ordinary L2 (`letE`, `ite`, `load`). The rest is unchanged: per-function translation
validation of T's output against an LLVM-IR semantics of the subset, every IR UB a term fault. **60–150 builds stands** (the zero
fill was one rule among the subset's shapes; no measured basis to cut the band). A cheaper partial step now exists and is NOT C:
a stored-move-independent `--movechk` (probe every formed pointer, not only stored ones) would close F1 for new intakes, priced the
way row 730 was (measure acceptance, then the chain): an estimate of 2–6 logs, unmeasured.

## ADDENDUM 4 — F1 CLOSED for hardened intakes; ADDENDUM 3's F1 sentence corrected (2026-12-05 12:11 PST, the 174th head; row 737)
ADDENDUM 3 (blob 460952e017ea, the version the helm holds to 12-12; *[2026-12-21: the history is rewritten once for publication, and that
version of this page is then blob 652080e3e7d4]*) says adler's F1 shape "(a pointer moved out and back, never
stored) is NOT" closed. **That overstated the gap, and the gap is now closed.** Measured (RESULTS-T-MOVEFORM, 7/7): T already
REFUSES a pointer moved out and back in registers (`*(p + 20 - 19)`: "a GEP of a GEP", in every mode) and a compare between two
pointers; a formed pointer stored into a slot is probed by `--movechk`. What T accepted unchecked were three ESCAPES of a pointer
formed in registers: a `ptrtoint` into a difference, a `ret ptr`, and a null compare. T's new opt-in `--movechk-formed` probes each
with the store probe's statement; every probe types in S2-B (bf-506), and no object in the corpus has such an escape (no committed
or queued term changes). It cost 1 Lean log, inside the 2–6 estimate. **So both recorded safe-direction misses (§2) are now closed
for an intake taken in the hardened mode (`--poison-join --movechk --movechk-formed`).** What stays: T is trusted; the closing
argument rests on a text read of T's eight acceptances of a pointer operand, not a proof; the differentials remain samples. Option
C's kind and its band (60–150) are unchanged; it loses one more rule to model for hardened terms (the formed-pointer escapes).
