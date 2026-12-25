# RESULTS — STATUS-vir row 722 cares_encode stage 0a: the 1.11.0 writer's cap-var term (PREDICTIONS-CARES-ENCODE-CV0, pinned 12d4de7)

Scored by the 171st vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_cares_encode_cv0.py and the stage
census's `cares_enc` program (12d4de7, 15:21:45); T run; the emission and the probe committed before any build (dcfb3fa, 15:22:27);
bf-444.

| id | measured | verdict |
|---|---|---|
| EC1 | T rc 0: `ACCEPTED object-CARES/cares_encode.O0.ll: fn=cares_encode blocks=33`; `def tl_cares_encode_mcv  : Code` (no parameters); the CAP-VAR header reads `Γ₀ = [CAP_name, CAP_q0]`; needles: 78 `.letOp` (49 `.m`, 23 `.load`, 6 `.store`), 29 `.letE`, 0 `.const (.cap`. | **HOLDS** |
| EC2 | bf-444: `saltbuild EXIT=0`, 0 errors in both orders; `wf_ev`, `fn_ev`, `ok2_ev` (true) and the control `wf_ev_short` (false) each on [propext]; one build. | **HOLDS** |
| EC3 | The probe written by the generator, `cmp`-equal to the pre-pin dry run, 28 lines. | **HOLDS** |
| EC4 | TL_cares_encode_mcv 2.6 s, CaresEncodeCvProbe 1.2 s (4.7 s wall, `ticket P2`). | **HOLDS** |
| EC5 | The emission is one line per definition, so a line diff is empty of information (2 lines differ, the body and the entry). Measured at TOKEN level instead (difflib over both terms' token streams, the 1.12.0 term with its function name replaced): **15 differing spans of 18,759 tokens each**, every one len's width or a len op: `.w64`→`.w32` and `Width.w64.n`→`Width.w32.n` (12, len's constants: the entry, blocks 0, 7 and 14's literal), `.bin .add .w64`→`.chk .addNsw .w32` (block 14), `.ult .w64`→`.slt .w32` (block 16), `.p8_64`→`.p8_32` (block 18's trunc). No other token differs. | **HOLDS** |

**5 of 5 HOLD.** The pin's EC5 named a LINE diff; the emission's shape made that instrument blind, and the measurement moved to
tokens (scratch script; the method is stated above so it can be re-run). The census's stage-0a row for `cares_enc` holds bf-444.

**Next: stage 0b**, the CV port of row 709's four files (GreenCaresP1, -P1V1, -P1V2, -P1VT; namespace Brownfield.CP) onto this
term by tools/cv_port.py, the opened-name census run before its pin.
