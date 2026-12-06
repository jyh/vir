# RESULTS — STATUS-vir row 755: the HARDENED fault witnesses (pinned 2225ad5)

Scored by the 180th vir head on local branch `brownfield-layer`. The order: the probe bf-652 and the pin with
tools/mk_refute_j.py (2225ad5); the objects, bf-653's log and the red (0fccc1c); bf-654 (the red, foreground).

**Both bugs survive hardening, at the same place.** c-ares 1.11.0's writer and sudo 1.9.5p1's `unescape`, translated with a
read of a non-byte cell faulting (`--poison-join`), still stick on their bug inputs (`\.`; V1 and V2), whose cells are all bytes,
at the plain refutations' own probes, a few steps later (667 against 622; 209 and 297 against 182 and 252). So no triple over
the hardened vulnerable terms holds from those stores, whatever its postcondition: the hardened claims' premise `hbyte` hides
neither bug. The fix packet's part 3 now exists hardened for both pairs (FIX-PACKET-AUDIT gap 1).

| id | measured | verdict |
|---|---|---|
| HR1 | TL_cares_encode_mcj and TL_unesc_packed_mcj are the scratch prints byte for byte; RefuteJ and the red are the dry run byte for byte (`cmp`, four files). | **HOLDS** |
| HR2 | bf-653: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the three new files (TL_unesc_packed_mcj 1.5 s, TL_cares_encode_mcj 2.8 s, RefuteJ 3.2 s, the kernel's `decide`s included); `p1Cj`, `controlsCj`, `p1_refuted_j`, `controlsj`, `p1_refuted_V2j`, `p1_refuted_V1j` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HR3 | By tokens (scratch hr3.py, statement spans by stmt_end.py's rule): `p1_refuted_j` (39), `p1_refuted_V1j` (41), `p1_refuted_V2j` (41) EQUAL to their plain twins with only `tl_…_mc` → `tl_…_mcj`; control `p1_refuted_V1` against `p1_refuted_V2j` DIFFERS. | **HOLDS** |
| HR4 | bf-654 (audit, `p1Cj`'s index 2 → 3): `saltbuild EXIT=1`, **ONE error, at :28:2** (`decide` proved the proposition false), as pinned; `p1Cj` and `p1_refuted_j` read `sorryAx`; `controlsCj`, `controlsj`, `p1_refuted_V1j`, `p1_refuted_V2j` do not. | **HOLDS** |
| HR5 | 3 logs (bf-652 … bf-654) against the bound 4. `git diff --name-only --diff-filter=MDR 2225ad5^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 6: the tool, the probe, the two TL files, RefuteJ, the red). | **HOLDS** |

**5 of 5 HOLD.**

## What it says, and what it does not
- The refutations are over T's `--movechk` terms (`_mcj`), as the plain ones are over `_mc`, not over the cap-var terms the
  claims are about (`_mcvj`); that representation gap is the plain packet's too, and is unchanged here.
- The red shows the probe's location is load-bearing in the run (`decide` sees index 2, not 3); it does not test the fuel,
  which the refutation also uses (a fuel mutant would red the refutation's application as well: two errors).
- FIX-PACKET-AUDIT's gap 1 is closed; gaps 2 (hardened L2 item 5) and 3–4 (the c-ares sentence, generated diffs) remain
  (rows 756, 757). [Later: gap 2 closed by row 756, RESULTS-HARDENED-IJ-1; FIX-PACKET-AUDIT ADDENDUM 2.]
