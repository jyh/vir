# RESULTS-INETPTON-DIFF (STATUS-vir row 890; no Lean, no T code): scored against the pin 12cba07b

T's term for musl `inet_pton` v1.1.7 at row 887's stand-ins S1..S6 (object-NEXT887/obj/musl_inet_pton_v117__S6.O0.ll) agrees
with the native ASan binaries on **126,072 of 126,072 runs**: 15,759 cases in each of the 8 modes T accepts. That includes the
12 cases where the CVE-2015-1817 shape writes past the end of the LOCAL `uint16_t ip[8]`: ASan's stack-buffer-overflow at byte 16
on native, and T's store fault at element 8 of the `ip` region, in every mode. Both mutants red exactly their predicted cases.
**5 of 5 predictions HOLD.** T = tools/llvm2s1.py, sha256/16 2733de6f8015a0d3, unchanged.

| id | outcome (each read from its own output, in object-NEXT887/diff890/) | verdict |
|---|---|---|
| N1 | native.out: `run_native_890 rc=0`; v1.1.7 verbatim and S6, each in the `two`, `sa` and `as` layouts: 15,759 cases, 0 with more than one outcome over the 6, 0 OTHER; 0 HANG to re-drive | HOLDS |
| N2 | `cmp model.table inet.native.txt`: 0. Both read sha256/16 5d07e606072b7a0c. The native tally is the model's: OK af=2 ret 0 7,331, ret 1 81; OK af=30 ret 0 8,164, ret 1 157; ret −1 7 + 7; `ASAN:stack-buffer-overflow WRITE at 16 of a 16-byte 'ip'` 12 | HOLDS |
| N3 | diff.out: AGREE in each of the 8 modes, 15,759 of 15,759; `runs 126072, agree 126072, differ 0`; rc 0 | HOLDS |
| N4 | mutant-FIX6.out (v1.1.8's two hunks on S6): each of the 8 modes `agree 15747 of 15759`, every differ `ASAN:stack-buffer-overflow WRITE vs T done 0` ×12; total differ 96 = 8 × 12; rc 1 | HOLDS |
| N5 | mutant-SHR0.out (`ip[j]>>8` by 0): each of the 8 modes `agree 15611 of 15759`, every differ `OK 1 vs T done 1` ×148; total differ 1,184 = 8 × 148; rc 1 | HOLDS |

**What it says.** At the stand-in level, T's term for inet_pton meets native cell for cell. That covers the return value, all of
a0's bytes (FILL where never written) and the overflow of a local array. Before this, no CVE in the campaign sat in a local
array. It also holds in the two one-region layouts, where s and a0 share one heap block at the offsets T's `--one-region`
assumes. The mutants show the comparator sees both sides. FIX6 turns exactly the 12 overflows into a clean `return 0`, which
is what musl's fix does. SHR0 changes a0's even bytes in exactly the 148 valid IPv6 addresses (of 157) in which some group's two bytes differ.

**Limits, beside the verdict.**
- The population is GRAMMAR-BUILT (cases_890.py: V4, V6S, V6C, V6B, AFX), not exhaustive. It is 15,891 candidates, of which
  **132 that reach `need_v4` are EXCLUDED**: S6 drops v1.1.7's recursive IPv4 parse there, so there S6 is not v1.1.7, and this
  result says nothing about the IPv4-tail path. Writing T a rule or a named deviation for that call is an intake's act, not this one's.
- S1–S6 are MEASUREMENT stand-ins (row 887), not objects of record. N1 shows v1.1.7 and S6 agree natively on the population.
- T's term runs on T's reference interpreter (`llvm2s1.interp`), not on L1/L2's Lean semantics. The native side is Apple clang
  -O0 with ASan on this box, with this box's af constants (AF_INET 2, AF_INET6 30). af = 10 is Linux's AF_INET6, here an
  unsupported family.
- Without `--frame-cap`, T zero-fills the `ip` it allocates, while C leaves it uninitialised. The model asserts that no `ip`
  element is read before its write on the population (outside `need_v4`), and N2 holding on all 15,759 cases is consistent
  with that.
