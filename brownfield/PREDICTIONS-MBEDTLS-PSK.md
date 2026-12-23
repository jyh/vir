# PREDICTIONS-MBEDTLS-PSK (STATUS-vir row 889; no Lean, no T code): pinned BEFORE the run

The measurement behind PRICE-MBEDTLS-PSK. Object: the kit's two extracts of mbedTLS `ssl_parse_server_psk_hint`
(object-NEXT887/obj/mbedtls_psk_hint_v270.c, VULNERABLE, CVE-2018-9989; mbedtls_psk_hint_v272.c, FIXED). Tools:
object-NEXT887/price889/standin_889.py (two cumulative MEASUREMENT stand-ins per version, S1 and S2, named in its docstring)
and run_889.sh (stand-ins, -O0 IR by the kit's clang line, then the kit's reach_887.py over the two originals and the four
stand-ins). T = tools/llvm2s1.py at the pin's HEAD, sha256/16 2733de6f8015a0d3 (the r887 page's T; no commit to it or to
cut_planner.py since bcdcc174). Every prediction is read from run_889.sh's own outputs.

| id | prediction | WRONG IF |
|---|---|---|
| MP1 | standin.out: 4 files written, every substitution matching exactly its stated count; standin rc 0 | any REFUSED line, rc ≠ 0 |
| MP2 | build.out: 4 lines, each `clang rc=0` and `defines=1` | any other rc or define count |
| MP3 | CONTROL: reach.out's blocks for the two ORIGINALS equal reach-candidates.out's blocks for them, byte for byte (54 modes each: D16 0/16, REC 0/18, WIDE 0/20) | any byte differs |
| MP4 | v270__S1 and v272__S1 (G4/G5 removed, `end` still a pointer): refused in EVERY mode, 0 of 111 each (D16 16 + REC 37 + WIDE 58), and no refusal is a G4/G5 refusal of the originals (`gep on a non-pointer` :1189, `out-tag` :985) | a mode ACCEPTED, a :1189 / :985 line, or a mode count ≠ 111 |
| MP5 | v270__S2 and v272__S2 (`end` an index too): ACCEPTED in at least one of their 54 modes each (D16 16 + REC 18 + WIDE 20) | either refused in all 54, or a mode count ≠ 54 |

Mode counts derived from reach_887.py, not typed: one_region_specs over P pointer parameters gives P x (2^(P-1) - 1) specs;
WIDE = 2 x (1 + specs); REC = 9 flag sets without one-region + 1 with it x specs (the originals' REC 18 at P = 3, specs 9).
S1 has P = 4 (ssl, buf, pi, end): specs 28, WIDE 58, REC 37. S2 has P = 3 (ssl, buf, pi): specs 9, WIDE 20, REC 18.

What each outcome would mean for the price: MP4 holding says the relational pointer compare is a construct T has no rule for
(B2 covers `eq`/`ne` only), so the price carries TWO rules, the cursor and the compare. MP5 holding says nothing else stands
behind them in this function; MP5 failing names the next refusal, which the price then carries as a third item.
