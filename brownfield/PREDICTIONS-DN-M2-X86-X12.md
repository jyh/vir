# PREDICTIONS-DN-M2-X86-X12 — STATUS-vir row 875, stages X1 and X2: M2's `__dn_expand` at x86, its VALUE and its OUTPUT (pinned before the builds)

Written 2026-12-07 by the 235th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-1036 … bf-1039**; no Lean was run
for this page and no probe (v1.1.2's row 851 ran one, bf-974). The stage is PRICE-MUSL-M2-X86's X1/X2 (2–5 logs), after row 874
(RESULTS-DN-M2-X86-S3D, 0cd76e89: `dnM2_srcInRange_typed`), in v1.1.2's X1/X2 form (RESULTS-DN-X86-X12: 7 of 7). **ASSUMED (B1,
T's ONE-REGION rule): end and src are offsets into base's region within its length.**

## 1. Read before the pin (no Lean)
- **The generator ran its every capture and check against M2's files and refused none** (`python3 -I tools/mk_dn_m2_x86.py
  --outdir <scratch>`, rc 0): `dnM2_value_typed`'s binders through `(hwf : …)` (TransferDnM2), its value
  `(.const (.bits .w32 (BitVec.ofInt 32 r.1)) : Atom₂)`, `dnM2_claim_x`'s application, TransferDnM2's opens, `dnM2_lowerT_link`'s
  term and cap order [dest, base], `dnM2_frag_eD`/`dnM2_frag_typed`, hP's and the post's regions (base Lb, dest Ld; the post changes
  dest only, to `dnPut dest r.2 gd`), EnvDnM2's `compile_refines_noovf ΓdnM2 [true, true] (eTyDnM2 en src space) dnM2Tr`,
  `envRel_cap2`'s two lookups, GreenDnJ's B1/SpaceOK/MsgLen, SrcDnM2T's `dnM2_srcInRange_typed` binders, and the statics'
  explicit binders (StaticsDnM2, TypedDnM2: four take the parameters, `dnM2_ok2` one `inRange` each, `dnM2_good`/`dnM2_hlen` the caps).
- **What differs from v1.1.2's statement, by capture only:** `dnM2_value_typed` takes the fuel `(n : Nat)`, the spec's result
  `(r : Int × List Int)` and `hSpec : DNS.dnSpecM2 (msgOf base fb en) en src space n = some r`; both x86 theorems carry them as
  binders, the value is `bits 32` of `r.1`, and dest's read-back is `dnPut dest r.2 gd`. So X1/X2 state the x86 value and output
  at ANY fuel at which M2's spec returns r (S12's form; `dnM2_value_typed_total` gives such an r at `dnBoundM2`).
- **Shadowing census:** the two added names that are also template locals: `n` (`obtain ⟨n, …⟩` twice inside `dnM2_noFaultPV`'s
  proof, each used only locally after its binding; the captured fuel is used only in the first line, before them); `r` and
  `hSpec` are template locals nowhere. tools/open_census.py on the dry X86DnM2/X86OutDnM2: 0 findings.

## 2. The objects
- `tools/mk_dn_m2_x86.py` (new): tools/mk_dn_x86.py by an EXACT ordered token rename (30 rules, each matched at least once:
  the module names, the captured declaration names dn_* → dnM2_*, eTyDn → eTyDnM2, the reds' namespaces RXM2/ROM2), then hand
  edits to prose only (its docstring, the refuse prefix, three Lean docstrings). mk_dn_x86.py is not edited.
- `Brownfield/S2B/X86DnM2.lean` (GENERATED): `dnM2_ranges`, `dnM2_noFaultPV`, `dnM2_x86j_value` (ONE application of
  `S3.B.G.compile_x86_noovf`, ONE rewrite by `dnM2_value_typed`), and `#stmt_id` against G.
- `Brownfield/S2B/X86OutDnM2.lean` (GENERATED): `dnM2_x86j_out`, X1's text through `S3.B.G.compile_x86_mem`, every cell of base
  and dest read back.
- `attempts/X86DnM2Red.lean` (X1 with envRel_cap2's two lookups swapped; `RED-SITE 44:40`) and `attempts/X86OutDnM2Red.lean`
  (dest's read-back at the OLD contents `gd`; `RED-SITE 63:57`), each site printed by the generator from the file's bytes.

## 3. Predictions
| id | prediction |
|---|---|
| MG1 | bf-1036 `Brownfield.S2B.X86DnM2`: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; 3 axiom lines (`dnM2_ranges`, `dnM2_noFaultPV`, `dnM2_x86j_value`), each a subset of `[propext, Classical.choice, Quot.sound]`. |
| MG2 | bf-1037 `attempts/X86DnM2Red.lean`, after bf-1036: `saltbuild EXIT=1`; exactly ONE error in both orders, at **44:40**, "Application type mismatch" (the swapped environment). |
| MH1 | bf-1038 `Brownfield.S2B.X86OutDnM2`, after bf-1036: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`; 1 axiom line, `dnM2_x86j_out`, within the three. |
| MH2 | bf-1039 `attempts/X86OutDnM2Red.lean`, after bf-1038: `saltbuild EXIT=1`; exactly ONE error in both orders, at **63:57**, "Application type mismatch" at dest's `readback_cell`. |
| MX3 | **4 logs** for row 875: bf-1036 … bf-1039 (the price: 2–5). |
| MX4 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |
| MX5 | A fresh regeneration into scratch after the builds: the four files, 4 of 4 `cmp` 0, the two RED-SITE lines printed again. |

## What would show it wrong
- A green red at the value rewrite or at `dnM2_noFaultPV`'s claim application: the captured argument lists (now with n, r, hSpec)
  do not apply in the template's positions.
- A red at the fuel's shadowing inside `dnM2_noFaultPV` (a local `n` meant as the captured one, or the reverse).
- An import clash between X86Gen and M2's S12/S3 stack (never imported together before).
- A red's error not at its printed site, or more than one: the red does not exercise the one changed argument.

## What it completes
With MG1 and MH1, M2 has x86 theorems in v1.1.2's form: its value and both regions' contents at x86. Next is row 876 (the witness).
