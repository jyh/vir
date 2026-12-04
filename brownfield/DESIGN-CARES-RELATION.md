# STATUS-vir row 709 step 6, S6d and S6e: the DESIGN (no Lean yet; the next head pins PREDICTIONS before its first build)

Written 2026-12-04 by the 166th vir head, after S6a–S6c (RESULTS-CARES-SIZE-VALUE, -COUNT-VALUE, -TIGHT) and the design check
tools/cares_rel_check.py (5800a62), which validated every definition below against cares_native's instrument on 5,471 names.

## S6d: the relation off the bug (a lemma over the spec; no T term)
Definitions, list form, as transcribed in cares_rel_check.py:
- `escEnd : List Nat → Bool`: lab's own scan ends at the list's end on an escape pair whose escaped byte is '.'
  (`[] | [_] => false`; `b :: c :: r`: b = 46 → false; b = 92 → if r = [] then c = 46 else escEnd r; else escEnd (c :: r)).
  Structural.
- `endsEscW : List Nat → Prop` by encW's recursion (well-founded on length, encW's `decreasing_by`): [] or a leading '.' → False;
  a label over 63 → False; the rest empty → escEnd s; else endsEscW (rest.drop 1). `endsEscL s := endsEscW (D4's input)`.
- `cntL s := 1 + lc s + (if s ≠ [] ∧ s.getLast? ≠ some 46 then 1 else 0)` (lc is GreenCaresCountV's).
The lemmas, in this order (each by lab's or encW's own recursion):
- (A) `lab_lc : lc s = (lab s).1.length + lc (lab s).2` (structural, lab's three cases).
- (B) `lab_rest : (lab s).2 = [] ∨ ∃ R, (lab s).2 = 46 :: R` (structural).
- (C) the last byte: ∃ raw, s = raw ++ (lab s).2; so with rest 46 :: R, `s.getLast?` is R's last, or 46 when R = [].
- (D) rest = [] and s ≠ [] → (`s.getLast? = some 46` → escEnd s) (a label ending without a separator ends on '.' only when the
  '.' is escaped).
- **MAIN:** `¬ endsEscW s → (encW s).1.length ≤ 1 + lc s + tl s` (tl the `if` above), by strong induction on s.length, unfolding
  encW and endsEscW with `simp only [encW, if_neg …]` (they are well-founded: never `decide`, a seat card).
  The cases: [] (1 ≤ 1); a leading '.' or a label over 63 (0 ≤ …); rest = [] (|l| + 2 = 1 + |l| + 1, by (A) and (D));
  rest = 46 :: R (1 + |l| + W(R) ≤ 1 + |l| + 1 + lc R + tl R, by the IH on R, (A) and (C); R = [] gives equality).
- Then on enc (D4: "." gives 1 ≤ 2) and on names: `bsR`'s last byte is `byt name fn (z − 1)` (a bsN lemma by induction on k),
  so cntK name fn z = cntL (bsR name fn z 0).

## S6e: the version theorem
For a name off the bug (¬ endsEscL s) in both domains (NoZ, z < 2^63 for p2's size, cntK < 2^31 and labsLt (2^31) for p1):
- p1: `cares_count_value` gives the room cntK; S6d gives |(enc s).1| ≤ cntK; `cares_p1_value_tight` in a room of cntK gives
  retC (enc s) and (enc s).1;
- p2: `cares_size_value` gives z + 2; |(enc s).1| ≤ z + 2 (from the S6d MAIN with lc s ≤ |s|, or from step 4 directly);
  `cares_fixed_value_tight` (or step 4's `cares_fixed_value`) gives the same post.
The theorem states each version as its size triple AND its writer's triple in a room of that size, with ONE post. The L2
composition is by statement (the caller's allocation is not a term). A closed witness off the bug, and on the bug the refutation
of step 3 (RefuteCares) shows why the clause is needed.

## Pitfalls already paid for (cards)
a seat card; a seat card (a red's downstream errors); a seat card (a red
must `clear` the premise); a seat card (`wc -l` the draft before pinning a line row);
a seat card; a seat card (state a read-back at T's Width form).
