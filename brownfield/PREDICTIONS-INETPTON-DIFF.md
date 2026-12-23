# PREDICTIONS-INETPTON-DIFF (STATUS-vir row 890; no Lean, no T code): pinned BEFORE either side runs

T's term for musl `inet_pton` v1.1.7 at row 887's stand-ins S1..S6 (object-NEXT887/obj/musl_inet_pton_v117__S6.O0.ll)
against the native ASan binaries, in row 888's form (tools/cjson_minify_diff.py). T = tools/llvm2s1.py, sha256/16
2733de6f8015a0d3 (the r887 page's T, unchanged). Every figure below is read from the pin's own outputs, never typed:
object-NEXT887/diff890/model.out (the pin-time model's tally), model.table (its PREDICTED native table, sha256/16
5d07e606072b7a0c), modes.out, modes-FIX6.out and modes-SHR0.out (tools/inet_pton_diff.py --modes: 8 of 8 modes ACCEPTED for each).

**The population** (cases_890.py, grammar-built, not exhaustive): 15,891 candidates, of which the model EXCLUDES 132 that
reach `need_v4`, the path S6 drops (v1.1.7 recurses into the IPv4 parser there). That leaves **15,759 cases**. Every
result is about that population, and the RESULTS names the exclusion beside its verdict.
**The model** (model_890.py, a line-by-line transcription of S6's C): OK af=2 ret 0: 7,331 · ret 1: 81; OK af=30 ret 0:
8,164 · ret 1: 157; OK af=0 and af=10 ret −1: 7 + 7; **WRITE past `ip[8]`'s end at element 8: 12** (CVE-2015-1817's
shape: a group after a '::' that starts at element 7).

| id | prediction | WRONG IF |
|---|---|---|
| N1 | run_native_890.py rc 0: every case has ONE outcome over 2 builds (v1.1.7 verbatim and S6) x 3 layouts (two, sa, as); 0 OTHER; 0 still HANG after the alone re-drive | any DIFFER, OTHER or HANG line; rc ≠ 0 |
| N2 | inet.native.txt equals model.table byte for byte (`cmp`): the model's 15,759 lines, the 12 bug cases each `ASAN:stack-buffer-overflow WRITE at 16 of a 16-byte 'ip'` | cmp ≠ 0 |
| N3 | tools/inet_pton_diff.py on S6: AGREE in each of the 8 modes, 15,759 of 15,759; runs 126,072, differ 0; rc 0. The 12 bug cases are T's `store index fault` at i=8 on the ip region (P = 2000 under framecap, else T's alloc base) | any mode with a differ |
| N4 | mutant FIX6 (v1.1.8's two hunks on S6): in each of the 8 modes it differs on exactly **12** cases, every one `ASAN:stack-buffer-overflow vs T done 0` | another count, or another differ kind |
| N5 | mutant SHR0 (`ip[j]>>8` shifted by 0): in each of the 8 modes it differs on exactly **148** cases, every one `OK 1 vs T done 1` (a0's bytes) | another count, or another differ kind |

N4 and N5 run against S6's native table, so a mutant's reds are the comparator SEEING the change. Their counts come from
model.out (`mutant FIX6 … 12`, `mutant SHR0 … 148`), derived case by case from the model, not typed.
What the verdicts would mean: N3 holding says T's term for the stand-in agrees with native, the overflow of a LOCAL
array included. No real CVE in the campaign sat in a local array before (the r887 page). It does not speak to v1.1.7
itself on the excluded 132, and the stand-ins S1–S6 remain measurement stand-ins, not objects of record.
