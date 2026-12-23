# STATUS-vir row 528, piece R3: the router RUN at the witness — predictions, pinned BEFORE any R3 library line

Written 2026-12-01 by the 122nd vir head on local branch `brownfield-layer`, after R2 (RESULTS-ROUTER-R2, fecaa84) and a probe.
The probe is k7/attempts/RouterR3Probe.lean on the main tree's local `router-concrete` (5f9a5a3), and it is GREEN at k7-046 in
5 s. **What the probe printed** on brownfield's choices (ilen 15, base 0x400000, restated for k7): the router's code is **9,042
bytes** in **651** placed instructions, and the stub is **35 bytes**, so layR's stubRet 0x400023 is base + 35. The closed
`decide` for bytes + 0x400000 < 2^47 elaborates under land11's options. **When this file is committed, no R3 library line
exists.**

## The objects (appended to k7/K7/RouterConcrete.lean; the red is k7/attempts/RouterR3Mut.lean, built FIRST)
- `ilenR`, `baseR`, `CR`, `PR` (land11's Cl11/Pl11 shape over the router's lowering);
- `bytesR : bytes CR (allCode CR …) = 9042` and `stubR σ`, `retcR σ`;
- `canonical_of_lt` and `asm_at_le`, restated from brownfield X86Concrete, then `hcanonR` (land11's hcanon11 form);
- `router_x86_run`: router_triple_x86_proved_p at C := CR, P := PR, L := layR σ, s := cpuR σ p baseR.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| RT1 | `router_x86_run` keeps the router theorem's SOURCE-side premises (hreg, the four S/T bounds, hw, hpl, hc, hs, hev) and adds ONLY hwin. **Every code- and machine-side premise is discharged:** hCdef and hP by `rfl`, hC by `decide`, hb from bytesR, hN by `decide`, hL by layR_ok, hcanon by hcanonR, hretc by retcR, hstub by stubR, hD by driverCall_r, hrip by `rfl`, hlive by hlive_r. | the statement in the source | another premise kept or added | blind |
| RT2 | bytesR = 9042 and stubR close by `decide`: bytesR under land11's two options, and stubR and retcR after `simp only [layR]`. | the source; the log | another method or option | blind |
| RT3 | **Exactly three new lemmas besides the four facts:** canonical_of_lt and asm_at_le, restated verbatim apart from the namespace, and hcanonR in hcanon11's form. | the source | another lemma | blind |
| RT4 | **The red** (bytesR claimed = 9041, one short, as land11's Land11Mut) has **exactly ONE error, at bytesR's `decide`.** hcanonR and router_x86_run still close, since they use the sorried fact's statement. | the red's log | 0 errors, more than 1, or one elsewhere | blind |
| RT5 | Axioms at most propext, Classical.choice and Quot.sound for every R3 declaration. **R3 ≤ 70 library lines, ≤ 3 builds after the probe** (the red, then the library at most twice), each `ticket P1` at a rev-parse-matched sha. | `#print axioms`; the logs | another axiom; more lines or builds | blind |

**What would show this file wrong:** a row edited after the library's R3 lines or the red are committed.
