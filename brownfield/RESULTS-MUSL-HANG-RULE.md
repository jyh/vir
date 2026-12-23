# RESULTS-MUSL-HANG-RULE — STATUS-vir row 840: the native census's HANG rule (PRICE-MUSL-DN-0B FINDING 2)

Written 2026-12-06 by the 206th vir head on local branch `brownfield-layer`. Python + native, 0 logs. The row's acceptance (STATUS
row 840, committed at the seat before the change): an arm red on the old rule and green on the new, and every committed census
figure reproduced.

## The defect
`object-MUSL/dn_census.py` read HANG on a single 1 s wall-clock timeout. At load average 43, dn_cycle.py's first run read v1's T1
and P051 (ASan WRITEs on DEST) as HANG, and its control one more (dn-cycle-839.out, dn-cycle-839-control-nohook.out). A slow ASan
report is not a hang.

## The rule now
A run past 1 s is re-run at 5 s before it reads HANG (`LIMITS = (1, 5)`). A run past the last limit whose partial stderr (POSIX
`subprocess.run` attaches it to the timeout, as bytes) holds `AddressSanitizer` reads OTHER, never HANG; `classify` already reads
OTHER as UNEXPLAINED, so such a case fails the census loudly. dn_t_agree.py and dn_cycle.py import `run`, so they inherit it.

## The arm, red first (object-MUSL/dn_census_rule_check.py)
A shim gives the FIRST run of a case a 1 ms limit (the slowness, made certain); later runs pass unchanged.

| arm | old rule (dn-census-rule-840-red.out) | new rule (dn-census-rule-840-green.out) | mutant M840: a timeout never reads HANG (dn-census-rule-840-mutant.out) |
|---|---|---|---|
| H1 v1 T1 reads ASAN at DEST+4 | FAIL (HANG) | PASS | PASS |
| H2 v2 T1 reads RET -1 | FAIL (HANG) | PASS | PASS |
| H3 v1 T2 still reads HANG | PASS | PASS | **FAIL** (OTHER), alone |
| H4 a timeout mid-report (a planted partial ASan report) reads OTHER | FAIL (HANG) | PASS | PASS |

Every arm is shown able to fail: H1, H2, H4 on the old rule, H3 on the backward mutant (object-MUSL/mk_census_m840.py writes it
beside dn_census.py; it was deleted after its run). After the red run the arm gained `--census FILE` and a header line naming the
module it reads; the arms are unchanged.

## Reproduced on the new rule
- `python3 -I dn_census.py BUILD_DIR` (from object-MUSL/): byte-identical to the committed dn-census.out (`cmp` 0).
- `dn_t_agree.py tools/llvm2s1.py BUILD_DIR v1,v2 --live-load --hardened`: byte-identical to dn-t-agree-838-hardened.out.

## Limit
A true hang now costs 6 s, not 1 (13 on v1 per pass). A report slower than 5 s still reads OTHER, which the census then calls
UNEXPLAINED: loud, never a silent HANG.
