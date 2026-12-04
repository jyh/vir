/-
  STATUS-vir row 704 step 2 (PREDICTIONS-SUDO-ITEM5-LEAN): the fix packet's ITEM 5 for sudo CVE-2021-3156 (D6), as a theorem.
  p1 is sudo 1.9.5p1's VULNERABLE loop over k packed arguments, over T's UNMODIFIED `--movechk` term TL_unesc_packed_mc. On
  every input that never hits the bug, p1 has the SAME VALUE as the fix (p2, DV2's unesc_packed_value). "Never hits the bug" is
  the domain of row 704's census, DEFINED, not typed:
  - no argument `hitsBug` (unesc's recursion with one added clause: the scan stands on the argument's last byte, a backslash);
  - and S fits size (|S| ≤ D).
  On it, p1 returns user_args, leaves from unchanged, and leaves user_args holding S with its last byte overwritten by NUL; so do
  p2's runs (`unesc_item5`). Without the first clause the statement is FALSE for p1 (`p1_value_needs_domain`, DI4's V2).
  The case tree is DV1's and DV2's, at p1's block numbers (12 tested blocks, 0–11; block 12, for.end, is the chain's default,
  block_map's known split). p1 has no room
  check, so t < D comes from the invariant: S still holds the byte to be written, and |S| ≤ D. No library file is edited.
-/
import Brownfield.GreenUnescD6V2
import Brownfield.RefuteUnescD6
import Brownfield.TL_unesc_packed_mc

namespace Brownfield.SP1
open VIRC VIRL1 VIRL2
open Brownfield.SL (sext8_ne not_dec_true)
open Brownfield.SU (PostV unesc unesc_keep unesc_sp unesc_esc bsR bsR_succ bsR_end byt isSp isSp_t isSp_f1 isSp_f2 put
  put_snoc put_nil rd_bs rd_sp rd_ge9 rd_le13 dec_false vT bv)
open Brownfield.SD (NoZr Seg joinS vOfP hOfP put_last eUnescPacked unesc_packed_value)

/-! ## p1's dispatcher -/

def DlP : Tm₂ := raiseT tl_unesc_packed_mc_body
def FatP : Atom₂ := .fix tunit tunit DlP

/-- T's dispatcher for unescape_packed (p1) is a `chain` of 12 tested blocks and a default (kernel-checked, every tag). -/
theorem sp_chain : tl_unesc_packed_mc_body =
    chain 0 (splitN 64 tl_unesc_packed_mc_body).1 (splitN 64 tl_unesc_packed_mc_body).2 := rfl
example : (splitN 64 tl_unesc_packed_mc_body).1.length = 12 := rfl

/-- Block 12, for.end, is the chain's default (spliced by tools/splice_default.py at LASTTAG 11, never typed): `*--to = '\0'`
  (its probe of user_args[t − 2] only when t ≠ 1), then `return user_args`. -/
def pRet : Code := (.ite (.prim .eq [(.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.var 0))))))), (.const (.int (-1)))]), (.const (.int 0))]) (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 0))))))))), (.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.var 0))))))), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0))))) (.letOp .load [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 0))))))))), (.prim .sub [(.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.var 0))))))), (.const (.int (-1)))]), (.const (.int 1))])] (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 1))))))))), (.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.var 1))))))), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0)))))))
theorem sp_default : (splitN 64 tl_unesc_packed_mc_body).2 = pRet := rfl

theorem FatP_subst (k : Nat) (v : Atom₂) : Atom.subst FatP k v = FatP :=
  Atom.subst_wfB FatP v (n := 0) rfl (Nat.zero_le k)

/-- p1's state: the tag, then [size, k, size.addr, k.addr] as `bits 64`, the offsets of to and from.addr, user_args's and from's
  capabilities, and 0 (block_map's ENTRY JUMP: no retval and no null flag in p1). -/
def sP (n : Nat) (sz kk sa ka : BitVec 64) (t o u f : Int) : Atom₂ :=
  .pair (.const (.int n)) (.pair (bv sz) (.pair (bv kk) (.pair (bv sa) (.pair (bv ka) (.pair (.const (.int t))
    (.pair (.const (.int o)) (.pair (.const (.cap u)) (.pair (.const (.cap f)) (.const (.int 0))))))))))

/-- The value triple from block n's entry over p1's term, with user_args's contents g. -/
def TVp (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (v0 : Atom₂) (hU : Int → Int) (n : Nat) (sz kk sa ka : BitVec 64)
    (t o : Int) (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatP (sP n sz kk sa ka t o ua fr)) (PostV fr ua Lf Lu ff v0 hU)

theorem goP {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatP)) = some (.const (.int t)))
    (hb : (splitN 64 tl_unesc_packed_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatP) Q) : Triple P (.app FatP a) Q :=
  enter t sp_chain ha hv hb h

theorem goRP {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatP)) = some (.const (.int 12)))
    (h : Triple P (((raiseT pRet).subst 0 v).subst 0 FatP) Q) : Triple P (.app FatP a) Q := by
  rw [← sp_default] at h
  exact enter_default 12 sp_chain ha hv rfl h

theorem jP {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatP a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatP a) Q :=
  jump_congr h ha ha'

/-! ## The domain (row 704's census: tools/sudo_item5.py `hitsBug` and `in_domain`, the same text) -/

/-- p1's defect on one argument: unesc's recursion with ONE added clause. True iff the scan stands on the argument's LAST byte
  and that byte is a backslash; p1 then escapes the NUL and reads on past the argument's end. -/
def hitsBug : List Nat → Bool
  | [] => false
  | [b] => b == 92
  | b :: c :: r => if b = 92 ∧ isSp c = false then hitsBug r else hitsBug (c :: r)

theorem hitsBug_keep {b : Nat} (hb : b ≠ 92) (r : List Nat) : hitsBug (b :: r) = hitsBug r := by
  cases r with
  | nil => simp [hitsBug, hb]
  | cons c r => simp [hitsBug, hb]

theorem hitsBug_sp {c : Nat} (hc : isSp c = true) (r : List Nat) : hitsBug (92 :: c :: r) = hitsBug (c :: r) := by
  simp [hitsBug, hc]

theorem hitsBug_esc {c : Nat} (hc : isSp c = false) (r : List Nat) : hitsBug (92 :: c :: r) = hitsBug r := by
  simp [hitsBug, hc]

/-- No argument hits the bug: for each argument end z in zs (Seg's least zeros), the bytes from o to z. -/
def NoBug (fr : Int) (ff : Int → Int) : Int → List Int → Prop
  | _, [] => True
  | o, z :: zs => hitsBug (bsR fr ff z o) = false ∧ NoBug fr ff (z + 1) zs

/-- unesc of a nonempty argument is nonempty: the byte to be written is still in S. -/
theorem unesc_len_pos : ∀ (l : List Nat), l ≠ [] → 0 < (unesc l).length
  | [], h => absurd rfl h
  | [_], _ => by simp [unesc]
  | b :: c :: r, _ => by unfold unesc; split <;> simp

section
variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {v0 : Atom₂} {hU : Int → Int}

/-! ## The blocks -/

/-- Block 12 (for.end, the default): `*--to = '\0'` at t − 1 overwrites S's last byte (put_last), then `return user_args`. -/
theorem d12V (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o : Int) (S' : List Nat)
    (hS : (S'.length : Int) = t) (h1 : 1 ≤ t) (ht : t ≤ sa.toNat) :
    TVp fr ua Lf Lu ff vT (put ua (S'.dropLast ++ [0]) fu) 12 sz kk sa ka t o (put ua S' fu) := by
  unfold TVp; refine goRP rfl rfl ?_; unfold pRet
  have hput := put_last ua S' fu hS h1
  by_cases ht1 : t = 1
  · subst ht1; vrunV FatP_subst
    refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))
  · vrunV FatP_subst
    refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))

/-- Blocks 10 and 11 (while.end, for.inc): `*to++ = ' '` at t < D ≤ Lu, then k.addr − 1 and `from++` over the argument's NUL
  (its probe reads from[o]), back to block 1 with P extended by the space (H1). -/
theorem d10V (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t)
    (h0 : 0 ≤ t) (htl : t < sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf)
    (H1 : TVp fr ua Lf Lu ff v0 hU 1 sz kk sa (ka + BitVec.ofNat 64 18446744073709551615) (t + 1) (o + 1)
      (put ua (P ++ [32]) fu)) :
    TVp fr ua Lf Lu ff v0 hU 10 sz kk sa ka t o (put ua P fu) := by
  unfold TVp; refine goP 10 rfl rfl rfl ?_; vrunV FatP_subst
  refine goP 11 rfl rfl rfl ?_; vrunV FatP_subst
  unfold TVp at H1
  rw [put_snoc ua P fu 32 hP] at H1
  exact jP H1 rfl rfl

/-- Block 9 (if.end), the join: the copy of from[o] to user_args[t] at t < D ≤ Lu, back to block 3 at (t + 1, o + 1). -/
theorem d9V (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t)
    (h0 : 0 ≤ t) (htl : t < sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf)
    (H3 : TVp fr ua Lf Lu ff v0 hU 3 sz kk sa ka (t + 1) (o + 1) (put ua (P ++ [byt fr ff o]) fu)) :
    TVp fr ua Lf Lu ff v0 hU 9 sz kk sa ka t o (put ua P fu) := by
  unfold TVp; refine goP 9 rfl rfl rfl ?_; vrunV FatP_subst
  unfold TVp at H3
  rw [put_snoc ua P fu (byt fr ff o) hP] at H3
  exact jP H3 rfl rfl

/-- Block 8 (if.then): `from++` past the backslash (its probe reads from[o]), then block 9 at o + 1. -/
theorem d8V (sz kk sa ka : BitVec 64) (t o : Int) (g : Int → Int) (ho : 0 ≤ o) (hoL : o < Lf)
    (H : TVp fr ua Lf Lu ff v0 hU 9 sz kk sa ka t (o + 1) g) : TVp fr ua Lf Lu ff v0 hU 8 sz kk sa ka t o g := by
  unfold TVp at *; refine goP 8 rfl rfl rfl ?_; vrunV FatP_subst
  exact jP H rfl rfl

/-- IL2: the inner loop at block 3, by strong induction on z − o. The invariant: `P ++ (unesc (bsR fr ff z o) ++ R) = S` (DV1's),
  |S| ≤ D, and the rest of the argument does not hit the bug. At a backslash the bug clause gives o + 1 < z, so the escape never
  reaches the NUL; no data test of p1's is needed for it. -/
theorem d3V {S : List Nat} (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (hSD : S.length ≤ sa.toNat) (s z : Int)
    (hs0 : 0 ≤ s) (hzL : z < (Lf : Int)) (hzz : BitVec.ofInt 8 (ff (fr + z)) = 0) (hnz : NoZr fr ff s z) (R : List Nat)
    (H10 : ∀ (t : Int) (P : List Nat), (P.length : Int) = t → 0 ≤ t → P ++ R = S →
      TVp fr ua Lf Lu ff v0 hU 10 sz kk sa ka t z (put ua P fu)) :
    ∀ (m : Nat) (t o : Int) (P : List Nat), m = (z - o).toNat → s ≤ o → o ≤ z → 0 ≤ t → (P.length : Int) = t →
      hitsBug (bsR fr ff z o) = false → P ++ (unesc (bsR fr ff z o) ++ R) = S →
      TVp fr ua Lf Lu ff v0 hU 3 sz kk sa ka t o (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P hm hso hoz ht0 hP hnb hall
    have ho : 0 ≤ o := by omega
    have hoL : o < Lf := by omega
    unfold TVp; refine goP 3 rfl rfl rfl ?_; vrunV FatP_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- from[o] is not zero, so o < z
      have hb : BitVec.ofInt 8 (ff (fr + o)) ≠ 0 := not_dec_true hc
      have hlt : o < z := by
        rcases Int.lt_or_eq_of_le hoz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hzz
      have hr := bsR_succ fr ff z o hlt
      -- t < D: the byte at o is still to be written, and |S| ≤ D
      have htl : t < sa.toNat := by
        have hl := congrArg List.length hall
        simp only [List.length_append] at hl
        have := unesc_len_pos (bsR fr ff z o) (by rw [hr]; exact List.cons_ne_nil _ _)
        omega
      -- every arrival at block 9 that copies the byte at o
      have H9o : P ++ (byt fr ff o :: (unesc (bsR fr ff z (o + 1)) ++ R)) = S → hitsBug (bsR fr ff z (o + 1)) = false →
          TVp fr ua Lf Lu ff v0 hU 9 sz kk sa ka t o (put ua P fu) := fun h hb' =>
        d9V sz kk sa ka hsz t o P hP ht0 htl ho hoL
          (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) rfl (by omega) (by omega) (by omega)
            (by simp; omega) hb' (by rw [List.append_assoc, List.singleton_append]; exact h))
      refine goP 4 rfl rfl rfl ?_; vrunV FatP_subst
      refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
      · -- a backslash at o
        have h92 : byt fr ff o = 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_true ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        -- THE DOMAIN AT WORK: the argument does not end in this backslash, so o + 1 < z
        have hlt1 : o + 1 < z := by
          rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
          · exact h
          · exfalso
            rw [hr, h, bsR_end, h92] at hnb
            exact absurd hnb (by decide)
        have hr1 := bsR_succ fr ff z (o + 1) hlt1
        have hall' := hall
        rw [hr, h92, hr1] at hall'
        have hnb' := hnb
        rw [hr, h92, hr1] at hnb'
        -- the escape: block 8, then block 9 copying c at o + 1
        have H8 : isSp (byt fr ff (o + 1)) = false → TVp fr ua Lf Lu ff v0 hU 8 sz kk sa ka t o (put ua P fu) :=
          fun hs => d8V sz kk sa ka t o _ ho hoL
            (d9V sz kk sa ka hsz t (o + 1) P hP ht0 htl (by omega) (by omega)
              (ih _ (by omega) (t + 1) (o + 1 + 1) (P ++ [byt fr ff (o + 1)]) rfl (by omega) (by omega)
                (by omega) (by simp; omega) (by rw [hitsBug_esc hs] at hnb'; exact hnb')
                (by rw [unesc_esc hs, List.cons_append] at hall'
                    rw [List.append_assoc, List.singleton_append]; exact hall')))
        -- a space after the backslash: block 9 copying the backslash at o
        have H9s : isSp (byt fr ff (o + 1)) = true → TVp fr ua Lf Lu ff v0 hU 9 sz kk sa ka t o (put ua P fu) :=
          fun hs => H9o (by rw [h92, hr1, ← List.cons_append, ← unesc_sp hs]; exact hall')
            (by rw [hr1]; rw [hitsBug_sp hs] at hnb'; exact hnb')
        refine goP 5 rfl rfl rfl ?_; vrunV FatP_subst
        refine ite_cases rfl rfl (fun hc4 => ?_) (fun hc4 => ?_)
        · have h32 : byt fr ff (o + 1) = 32 := of_decide_eq_true ((rd_sp _).symm.trans hc4)
          exact jP (H9s (by rw [h32]; rfl)) rfl rfl
        · have h32 : byt fr ff (o + 1) ≠ 32 := of_decide_eq_false ((rd_sp _).symm.trans hc4)
          refine goP 6 rfl rfl rfl ?_; vrunV FatP_subst
          refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
          · have h9 : 9 ≤ byt fr ff (o + 1) := of_decide_eq_true ((rd_ge9 _).symm.trans hc5)
            refine goP 7 rfl rfl rfl ?_; vrunV FatP_subst
            refine ite_cases rfl rfl (fun hc6 => ?_) (fun hc6 => ?_)
            · have h13 : byt fr ff (o + 1) ≤ 13 := of_decide_eq_true ((rd_le13 _).symm.trans hc6)
              exact jP (H9s (isSp_t h9 h13)) rfl rfl
            · have h13 : ¬ byt fr ff (o + 1) ≤ 13 := of_decide_eq_false ((rd_le13 _).symm.trans hc6)
              exact jP (H8 (isSp_f2 h32 (by omega))) rfl rfl
          · have h9 : ¬ 9 ≤ byt fr ff (o + 1) := of_decide_eq_false ((rd_ge9 _).symm.trans hc5)
            exact jP (H8 (isSp_f1 h32 (by omega))) rfl rfl
      · -- not a backslash: the byte at o is kept
        have hne : byt fr ff o ≠ 92 := by
          try simp only [Int.add_zero] at hc2
          exact of_decide_eq_false ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc2)
        refine jP (H9o ?_ ?_) rfl rfl
        · rw [hr, unesc_keep hne, List.cons_append] at hall; exact hall
        · rw [hr, hitsBug_keep hne] at hnb; exact hnb
    · -- from[o] is zero: o = z, the argument is written, block 10
      have hz : BitVec.ofInt 8 (ff (fr + o)) = 0 := dec_false hc
      have hoe : o = z := by
        rcases Int.lt_or_eq_of_le hoz with h | h
        · exact absurd hz (hnz o hso h)
        · exact h
      subst hoe
      rw [bsR_end] at hall
      exact jP (H10 t P hP ht0 hall) rfl rfl

/-- IL3: the OUTER loop at block 1, by induction on j, k.addr's value. The invariant: P ++ joinS o zs = S, |zs| = j, Seg o zs,
  NoBug o zs, 0 ≤ o, |P| = t ≥ 0, |S| ≤ D, and t ≥ 1 once j = 0. Block 1's test is decided by the stepper. -/
theorem d1V {S : List Nat} (sz kk sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (hSD : S.length ≤ sa.toNat) :
    ∀ (j : Nat) (ka : BitVec 64) (t o : Int) (P : List Nat) (zs : List Int), ka.toNat = j → zs.length = j →
      Seg fr Lf ff o zs → NoBug fr ff o zs → 0 ≤ o → (P.length : Int) = t → 0 ≤ t → (j = 0 → 1 ≤ t) →
      P ++ joinS fr ff o zs = S →
      TVp fr ua Lf Lu ff vT (put ua (S.dropLast ++ [0]) fu) 1 sz kk sa ka t o (put ua P fu) := by
  intro j
  induction j with
  | zero =>
    intro ka t o P zs hj hz _ _ _ hP _ h1 hall
    have hzs : zs = [] := List.eq_nil_of_length_eq_zero hz
    subst hzs
    have hPS : P = S := by simpa [joinS] using hall
    have htD : t ≤ sa.toNat := by rw [← hPS] at hSD; omega
    rw [← hPS]
    unfold TVp; refine goP 1 rfl rfl rfl ?_; vrunV FatP_subst
    exact jP (d12V sz kk sa ka hsz t o P hP (h1 rfl) htD) rfl rfl
  | succ n ih =>
    intro ka t o P zs hj hz hseg hnb ho hP ht0 _ hall
    cases zs with
    | nil => simp at hz
    | cons z zs' =>
      obtain ⟨hoz, hzL, hz0, hnz, hrest⟩ := hseg
      obtain ⟨hb, hnb'⟩ := hnb
      have hz' : zs'.length = n := by simpa using hz
      simp only [joinS] at hall
      have H10 : ∀ (t' : Int) (P' : List Nat), (P'.length : Int) = t' → 0 ≤ t' →
          P' ++ (32 :: joinS fr ff (z + 1) zs') = S →
          TVp fr ua Lf Lu ff vT (put ua (S.dropLast ++ [0]) fu) 10 sz kk sa ka t' z (put ua P' fu) :=
        fun t' P' hP' ht' happ => d10V sz kk sa ka hsz t' z P' hP' ht'
          (by have hl := congrArg List.length happ
              simp only [List.length_append, List.length_cons] at hl
              omega)
          (by omega) hzL
          (ih _ (t' + 1) (z + 1) (P' ++ [32]) zs' (by rw [toNat_dec64 ka (by omega)]; omega) hz' hrest hnb'
            (by omega) (by simp; omega) (by omega) (fun _ => by omega)
            (by rw [List.append_assoc, List.singleton_append]; exact happ))
      unfold TVp; refine goP 1 rfl rfl rfl ?_; vrunV FatP_subst
      refine goP 2 rfl rfl rfl ?_; vrunV FatP_subst
      exact jP (d3V sz kk sa ka hsz hSD o z ho hzL hz0 hnz _ H10 _ t o P rfl (Int.le_refl o) hoz ht0 hP hb hall) rfl rfl

/-- Block 0: size.addr := size, k.addr := k, to := user_args, from.addr := from, then the outer loop at (j = |zs|, t = 0,
  o = 0, P = []). -/
theorem d0V (size k : Int) (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (zs : List Int)
    (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)
    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) (sa ka : BitVec 64) (t o : Int) :
    TVp fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu) 0 (BitVec.ofInt 64 size) (BitVec.ofInt 64 k)
      sa ka t o fu := by
  unfold TVp; refine goP 0 rfl rfl rfl ?_; vrunV FatP_subst
  have H := d1V (ua := ua) (fu := fu) (S := joinS fr ff 0 zs) (BitVec.ofInt 64 size) (BitVec.ofInt 64 k)
    (BitVec.ofInt 64 size) hsz hSD _ (BitVec.ofInt 64 k) 0 0 [] zs rfl hk.symm hseg hnb (Int.le_refl 0) (by simp)
    (Int.le_refl 0) (fun h => absurd (List.eq_nil_of_length_eq_zero (by omega)) hne) (List.nil_append _)
  unfold TVp at H
  rw [put_nil] at H
  exact jP H rfl rfl

end

/-! ## The claims -/

/-- The lifted program: T's term for `unescape_packed(user_args, size, from, k)` as in sudo 1.9.5p1 (the VULNERABLE loop). -/
def eUnescPackedP1 (ua size fr k : Int) : Tm₂ := raiseT (tl_unesc_packed_mc ua size fr k)

/-- The entry with the dispatcher's fix atom FOLDED as `FatP` (spliced by tools/splice_entry.py, never typed). -/
theorem eUnescPackedP1_eq (ua size fr k : Int) : eUnescPackedP1 ua size fr k =
    .letOp (.m (.ofInt .w64)) [(.const (.int size))] tunit (.letOp (.m (.ofInt .w64)) [(.const (.int k))] tunit (.app FatP (.pair (.const (.int 0)) (.pair (.var 1) (.pair (.var 0) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap ua)) (.pair (.const (.cap fr)) (.const (.int 0))))))))))))) := rfl

/-- IL1: THE VALUE of p1 on the domain. sudo 1.9.5p1's VULNERABLE unescape loop, over k ≠ 0 arguments packed in one from region,
  over T's unmodified `--movechk` term. Beyond DV2's four hypotheses: no argument hits the bug, and S fits size. Then the result
  is user_args itself, from is unchanged, and user_args holds S with its last byte overwritten by NUL, then fu. -/
theorem unesc_packed_p1_value (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)
    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedP1 ua size fr k)
      (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) := by
  rw [eUnescPackedP1_eq]
  vrunV FatP_subst
  exact jP (d0V size k hsz zs hk hne hseg hnb hSD _ _ _ _) rfl rfl

/-- IL4: ITEM 5 OF THE FIX PACKET. On every input that never hits the bug, the vulnerable p1 and the fixed p2 (the patch sudo's
  maintainers shipped in 1.9.5p2) satisfy the SAME value triple from the same precondition: no run of either faults, and every
  run of either that finishes returns user_args, leaves from unchanged, and leaves user_args holding the same bytes. -/
theorem unesc_item5 (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)
    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedP1 ua size fr k)
        (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) ∧
      Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k)
        (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) := by
  refine ⟨unesc_packed_p1_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hnb hSD, ?_⟩
  have h := unesc_packed_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg
  simp only [vOfP, hOfP, if_pos hSD] at h
  exact h

/-- IL1's statement WITHOUT the domain's first clause (no argument hits the bug). -/
def P1ValueNoBugClause : Prop :=
  ∀ (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int), (BitVec.ofInt 64 size).toNat ≤ Lu →
    (BitVec.ofInt 64 k).toNat = zs.length → zs ≠ [] → Seg fr Lf ff 0 zs →
    (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat →
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPackedP1 ua size fr k)
      (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu))

/-- IL5: that statement is FALSE. DI4's V2 (`\` NUL `x` NUL `AAAA` NUL, k = 2, size 4) meets every other hypothesis, with
  |S| = 4 ≤ 4, and p1 sticks on it (RefuteUnescD6's p1_refuted_V2): its first argument is a lone backslash. -/
theorem p1_value_needs_domain : ¬ P1ValueNoBugClause := fun h =>
  Brownfield.SRD.p1_refuted_V2 _ (h Brownfield.SRD.bV2.length 0 Brownfield.SRD.LuV2 Brownfield.SRD.kV2 Brownfield.SRD.LuV2
    Brownfield.SRD.bV2.length (fun _ => 0) (Brownfield.SR.byteF Brownfield.SRD.bV2) Brownfield.SRD.zsV2 (by decide)
    (by decide) (by decide) Brownfield.SRD.segV2 (by decide))

end Brownfield.SP1

#print axioms Brownfield.SP1.d3V
#print axioms Brownfield.SP1.d1V
#print axioms Brownfield.SP1.unesc_packed_p1_value
#print axioms Brownfield.SP1.unesc_item5
#print axioms Brownfield.SP1.p1_value_needs_domain
