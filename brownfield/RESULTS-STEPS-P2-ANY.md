# RESULTS-STEPS-P2-ANY: how soon the hardened fixed loop of sudo 1.9.5p2 returns, on its whole domain (row 1079)

Scored 2026-12-22 by the 327th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-STEPS-P2-ANY (59e83310, with the price: 2 to 4 builds). Two builds: bf-1437 green, the three files at the first; bf-1439 the reds. Read on the same day by the 328th head, who wrote none of it (row 1080): the statements hold and no score changes.

**In one sentence** (`p2j_ran_args_steps`): let `from` hold any arguments, packed one behind the other, and let `size` be what sudo's caller computes for them, or more; the compiled loop, called at the addresses where `s4/` ran it, is back at its caller within 22,121 + 19,187 · (the cells of `from`) steps of the x86 model, with the arguments unescaped and joined in its buffer.
`p2j_ran_steps` says it of any bytes, any `size` and any k on which the source is safe, whether the k arguments are there or not.

| file | what is new |
|---|---|
| `Brownfield/S2B/MemSteps.lean` | `compile_x86_mem_steps`, which names no program: from a bound B on the word runs, for a source that does not fault and whose numbers stay in 64 bits, with room for the frames: the answer AND the final memory within B + 3 steps |
| `Brownfield/S2B/X86UjAnySteps.lean` | `p2_x86j_any_out_steps`, over any layout |
| `Brownfield/S2B/RanUjSteps.lean` | `p2j_ran_steps`, `p2j_ran_args_steps`, and the closed call `p2j_args_closed_steps`: `\` and `a`, back within 98,869 steps |

**What was there.** `unesc_x86j_steps` had the number, on calls where the k arguments are all there, and said nothing of memory. `p2j_ran` had the memory on the whole domain, and no number. The number did not need the domain: it bounds every run of the word program.

## Scores
| id | verdict | measured |
|---|---|---|
| SA1 | **HOLDS** | green at the first build; two builds of four; the six printed names on propext, Classical.choice and Quot.sound |
| SA2 | **HOLDS** | the three statements are those without a number, text for text, but for the name and the number. *This was compared on the generator's output before the pin was committed, so it was no longer a prediction then.* |
| SA3 | **HOLDS** | 22,121 + 19,187 for each cell of `from` |
| SA4 | **HOLDS** | `p2j_args_closed_steps` |
| SA5 | **HOLDS** | bf-1439 `saltbuild EXIT=1`, three errors at 38, 87 and 106 as pinned |
| SA6 | **HOLDS** | `s4/steps_sudo_any.py`, `logs/sudo1079-any-001.log`: 1,003 calls with one argument more than there is and `size` one less than the text, so that the room runs out first; processor and interpreter leave the same record on 1,003, the answer is NULL on 1,003, none is above the number; the largest share of it is 0.586. With half the rate 593 are above |
| SA7 | **FALSE as worded** | `Audit.lean` and `Audit2.lean`, generated lists of the theorems with a number, are rewritten with two names more. No proof is edited and no heartbeat limit is raised |

## Limits
- The number counts every cell of `from`, those behind the k arguments too. `unesc_x86j_steps_z` counts the bytes up to the last NUL only, and has the old domain and no memory.
- An upper bound: the dearest path for each byte, taken for all. The slowest input known takes 0.763 of it (row 1043).
- Steps of the x86 model, one for each instruction, and not time. The limits of `RESULTS-S4-SUDO-RAN-FIXED.md` hold here too.
- The call is not sudo's own: sudo hands its loop one pointer for each argument, and here they lie in one buffer.
