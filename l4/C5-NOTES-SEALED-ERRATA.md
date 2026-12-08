# Errata beside l4/C5-NOTES-SEALED.md (written 2026-12-08, STATUS row 952)

`C5-NOTES-SEALED.md` is sealed and is never edited (one commit, 41e5f81, the public rewrite of c55fac1: `L4-SHA-MAP.tsv` line
42). A non-author read (O88, row 510: 0 HIGH, 0 MED, 1 LOW, 1 NOTE) found the two items below. Each was checked at 42617c8, the
counts commit the note cites, and each is taken here. No figure, ratio or verdict of the note or of RESULTS-10 moves.

## C5N-E1 (LOW): "plus five smaller ones" (line 12) is six
The par closure has 12 blocks, and `harness/l4-counts-lean.tsv`'s `L4.Q3.par.closure` row names all 12. The note names six of
them (`glob_frame_out` and `glob_frame_in` are two). The other six are `progress_of_not_faults` 42, `store_frame_eq` 38,
`union_swap_mid` 32, `Ext.trans` 26, `not_term` 23 and `Ext.refl` 13, which total 174 tokens (1,398 − 1,224).
**Read line 12 as:** "plus six smaller ones (174 tokens)".

## C5N-N1 (NOTE): the binder hazard the Limits names fires once, on the block line 25 calls shared
- Lines 29-30 say that a local binder sharing a lemma's name would still pull that lemma in. It does here, once. V reaches
  `Ext.refl` (Safe.lean, 13 tokens) only through the case tag `refl` of an `induction` over `Steps₄`, in `R1_steps`
  (Values.lean line 223) and `R4_steps` (RouterV.lean line 819). That `refl` is the constructor of `Steps₄`, and no V proof uses
  the lemma. S's uses of `Ext.refl` are real applications. So "the two closures share one block" (line 25) is true of the
  measure's closures and not of the proofs, and V's "Safe.lean 13" (line 18) is that block.
- The parenthetical at line 29, "0 members reached only through a differently qualified token", reads 2 by the token:
  `Ext.trans`, in the par closure and in S, is reached only through `hx.trans` and `hσ.trans`. Those edges are true: field
  notation on an `Ext` hypothesis resolves to `Ext.trans`.
- **Read under Limits:** "The binder hazard fires once in these closures. V reaches `Ext.refl` only through the `refl` case tag
  over `Steps₄` (`R1_steps`, `R4_steps`), and no V proof uses it. `Ext.trans` is reached only through field notation
  (`hx.trans`, `hσ.trans`), which is a true edge. The measure's figures stand."
- Nothing moves. The figures are the declared measure's (addendum 7 fixed it first). V > S holds either way, and line 22's
  "V's 8,382" already leaves the shared block out.
