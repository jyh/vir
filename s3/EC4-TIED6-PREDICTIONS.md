# E-C4 (2), the other six members restated TIED — predictions

Written 2026-12-08, on branch row902 at 82e5aedf (jyh/vir#134's head; vir master 336ce2c0), before any file named below exists
and before any of them is built. Committed alone. It serves erratum E-C4 (errata/ERRATA-COMPILER.md): after #134 tied the
router's three, six members still state their machine clause in `compile_x86`'s untied form. Each tied form is a restatement by
E-C1's route, beside its original. Nothing proved is edited; no default target imports a new file, so no count moves.

## The members and their routes (read at 82e5aedf)
- **A1** `S3.compile_x86_proved` (s3/S3/Proved.lean:43): `compile_x86_tied`'s proof of clauses (1) and (3) (s3/S3/Tied3.lean:18),
  with `lift3u` and `word_no_fault` (as Proved's own proof uses them) in place of `lift3`. No FAULT clause, as the original.
- **A2** `S3.compile_x86_provedS` (s3/S3/Contain.lean:105): A1 with `hsub` and `lift3uS`.
- **A3** `S3.compile_x86_noarith` (s3/S3/NoArith.lean:449): clause (0) verbatim, and `compile_x86_noovf`'s three clauses
  (Tied3.lean:76) by its proof over `compile_x86_tied`, with `lower_noovf` (NoArith.lean:339) in place of `compile_noovf`.
- **A4** `S3.compile_entry_run` (s3/S3/Entry.lean:199): the same proof, applying A2's tied form in place of `compile_x86_provedS`.
- **B1** `K7.router_triple_x86_proved_p` (k7/K7/RouterProved.lean:16): R4 and A1 at the router F.
- **B2** `K7.router_entry` (k7/K7/RouterEntry.lean:147): A4 at the decider dF and F.

## The files (none exists at this commit)
- **s3/S3/TiedProved.lean**: `compile_x86_proved_tied`, `compile_x86_provedS_tied`, `compile_entry_run_tied` (A1, A2, A4). Its
  imports exist byte for byte at k7's s3 pin 859bce8 (Proved, Contain, Entry, Cross3, NoFault, compiler/VIRC/Driver: equal blobs).
- **s3/S3/TiedNoArith.lean**: `compile_x86_noarith_tied` (A3). NoArith.lean does not exist at 859bce8, so A3 stays in s3.
- **s3/tools/mk_tiedproved.py**: generates both. A premise list is the original's text; a conclusion is the tied clause text of
  Tied3.lean; A4's conclusion is A2's tied clauses through a TOKEN MAP (A2's names → compile_entry_run's arguments).
- **k7/K7/TiedProvedK.lean**: TiedProved's text copied into namespace K7 (k7/tools/mk_tiedk.py's shape: counted replacements,
  every other line byte-identical). **k7/K7/RouterTiedProved.lean**: `router_triple_x86_proved_tied_p` and `router_entry_tied`
  (B1, B2), each conclusion through a token map from the K7 copy's.
- **s3/probes/TiedNoArithWit.lean**, **k7/probes/RouterTiedProvedWit.lean** (+ a probe if a step count is needed), and one red
  each: **s3/mutants/TiedNoArithRed.lean**, **k7/attempts/RouterTiedProvedRed.lean**.

## Predictions
- **P1 (the map control).** Each token map, applied to the ORIGINAL generic text, reproduces the original instantiated text
  (whitespace flattened): `compile_x86_provedS`'s conclusion → `compile_entry_run`'s inner clauses (A4's map);
  `compile_x86_proved`'s clause (1) → `router_triple_x86_proved_p`'s machine conjunct (B1's); `compile_entry_run`'s conclusion →
  `router_entry`'s (B2's). The generator refuses if any of the three does not reproduce. So each tied conclusion is the original's
  instantiation, moved to the tied clauses and nothing else.
- **P2 (s3).** TiedProved and TiedNoArith reach `saltbuild EXIT=0` within at most 2 builds each, 0 errors counted in both orders,
  one `#print axioms` line per theorem (4), each within `[propext, Classical.choice, Quot.sound]`. Their proofs name, beyond what
  the originals and Tied3 already name, only `compile_refines_mem` (A1, A2), the new A2 (in A4) and `lower_noovf` (A3).
- **P3 (k7).** TiedProvedK builds at the 859bce8 pin with only its counted replacements, EXIT=0, 3 standard axiom lines.
  RouterTiedProved reaches EXIT=0 within at most 2 builds, 2 standard axiom lines; its proofs name, beyond what the originals name,
  only the K7 copies. No lemma about F's cells or layout (K7-a's rule).
- **P4 (A3's witness, MAIN side).** At s3/probes/TiedWit.lean's closed configuration (refuter D's: a store, a load, one-cell region,
  with no `int` arithmetic, so `Tm.noArith` holds by decide), `compile_x86_noarith_tied` applies with every premise discharged, and
  a theorem lands on its DONE disjunct with the word memory related at the concrete final store, RES refuted as TiedWit refutes
  it. EXIT=0 within at most 2 builds.
- **P5 (B1's witness, MAIN side).** At RouterWitP's zero world and its unchecked rig, `router_triple_x86_proved_tied_p` lands on
  the DONE disjunct with the memory relation at the concrete final store; OVF refuted by running the machine (a step count read
  by a probe, as row897's witness), RES by `resWhy_false`. EXIT=0 within at most 3 builds, probe included.
- **P6 (B2's witness, the floor).** At RouterEntryWit's closed program, `router_entry_tied` applies with every premise discharged
  (a `def` whose type Lean infers, as row 680's W7). The MAIN side through dF's ACCEPT and F's DONE is NOT predicted: it needs both
  programs run on the concrete machine; if attempted, it is priced and predicted in its own commit first.
- **P7 (the reds).** Each red moves ONE clause (1) memory relation to the initial store (`MemRel lay σ m′`): in s3, in
  `compile_x86_noarith_tied`; in k7, in the K7 copy of `compile_x86_proved_tied`. EXIT=1 with errors only at the moved theorem and
  at the theorems that apply it (k7: B1; B2 applies A4, which applies A2, not A1, so B2 has none). Exact sites and counts are
  pinned in each red's own commit, before its build.
- **P8 (the cost).** 9 to 14 logged builds in all (the price page's 9-11, widened for P5's probe and one retry per file).

## What would show these wrong
A map control that does not reproduce (P1: the original was not that instantiation, and the tied text would not be either); a
proof that needs a lemma beyond P2's or P3's list (the route is not E-C1's); a k7 build that needs an s3 change after 859bce8
(P3); a witness that cannot reach DONE (P4, P5).

## What these do not decide
No verdict is re-scored here. A1, A2 and A4 in s3 are witnessed only through their K7 copies (byte-identical by the generator's
check), because k7 pins s3 before TiedProved exists and the NC configurations live in k7: an S3-side witness would need k7's pin
moved. This is a LIMIT of the witnesses, stated before they are built.
