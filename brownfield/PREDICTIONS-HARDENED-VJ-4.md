# PREDICTIONS — STATUS-vir row 739 V4: the hardened x86j headline census at the new head

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the list below is committed and before the
census runs. V1–V3 are scored (RESULTS-HARDENED-VJ-1..3, 14/14). No Lean; no build log.

## The objects
- `tools/mk_headlines_x86j.py` (committed with this pin): HEADLINES-BROWNFIELD-X86-HARDENED.tsv from `git grep` at a commit (every
  column-0 `theorem` whose name contains `x86j` under brownfield/Brownfield; the needle allows digits). **Its control:** at 930c954
  it reproduces the committed list's two rows byte for byte (`diff` rc 0 under the header line).
- The list regenerated at 5c5e0ed (V3's results commit): **6 rows** — `cares_count_x86j_value`, `cares_fixed_x86j_value`,
  `cares_p1_x86j_value`, `cares_p1_x86j_value_tight`, `cares_size_x86j_value`, `cares_versions_x86j`.
- The census: `python3 -I harness/headline_apps.py --sha 5c5e0ed --list <brownfield>/HEADLINES-BROWNFIELD-X86-HARDENED.tsv` from the
  main checkout (the worktrees share one object store), its `--selftest` in the same session, the output saved as
  logs/ground-brownfield-x86-hardened-5c5e0ed.out.

## Predictions
| id | prediction |
|---|---|
| HG1 | The selftest passes (every arm sees its plant; 0 failed). |
| HG2 | **5 GROUNDED, 1 UNGROUNDED.** GROUNDED: `cares_versions_x86j` (X86WitEj's `example` applies it), `cares_fixed_x86j_value` and `cares_p1_x86j_value_tight` (applied in its proof), `cares_count_x86j_value` and `cares_size_x86j_value` (their own witnesses, rows 734/735). UNGROUNDED: `cares_p1_x86j_value`, the 1.11.0 writer in the z + 2 room, which no witness applies — as its plain twin `cares_p1_x86_value` was ungrounded in row 727's census (VW3). OPEN 0. |
| HG3 | No file that existed before this pin is modified except the list itself (`git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists only HEADLINES-BROWNFIELD-X86-HARDENED.tsv). |

## What would show this file wrong
a GROUNDED verdict for `cares_p1_x86j_value` (an application this head does not know of) or an UNGROUNDED one for the other five;
the generator not reproducing 930c954's list.
