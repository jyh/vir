/-
  STATUS-vir row 860 P5e (PREDICTIONS-MUSL-ITEM5-P5E; PRICE-MUSL-ITEM5 (a) P5e): EACH PART OF P5d's DOMAIN IS NECESSARY.
  P5d's `dn_item5` says that on `DNS.dnDom1` (END: v1.1.1's walk ends within v1.1.2's bound; COPY: every label it copies keeps
  |out| + b + 1 ≤ min(space, 254)) musl v1.1.1 and v1.1.2 satisfy the SAME total triple. Here, for each of the four classes off
  the domain, one closed witness meets EVERY hypothesis of `DnItem5` but the domain (its store meets the precondition and is
  well formed), breaks exactly the part of the domain its class names, and there `DnItem5`'s conclusion is FALSE while
  v1.1.2's half (H3's `dn_total`) holds:
  - OVERFLOW (D1, census T1): END holds; COPY fails even at room = space. v1.1.1 has no total triple for ANY post: its run
    faults (R's `DNR.v1_refuted_D1`, a plain `Triple` over `DNR.P2`, met here through `pre_conseq` and `sep_comm`).
  - CLAMP (D5, census T4): END holds; COPY fails at min(space, 254) and holds at room = space, so D5 is IN the domain were
    its room space. v1.1.1 RETURNS 256 (P5c's `dn1_claim` at the domain's fuel `dnBound end`), the spec's value is −1, and
    one run cannot carry both posts (`two_posts`).
  - BOUND (D6, census T11): COPY holds; END fails, yet v1.1.1 ends at fuel end and RETURNS 2; the spec's value is −1.
  - HANG (D3, census T2): COPY holds; END fails; v1.1.1's run never stops (`DNH.v1_diverges_D3`), so it has no total triple
    for ANY post (`TH.halts_not_diverges`).
  Each fact about a 256-byte message is decided by the kernel on the message itself, after one decided equation
  (`msgD5_eq`) rewrites `msgOf`; each heavy decision is TRUE, and every value comparison is a separate small decision.
  The witness stores D5 and D6 are GENERATED (tools/mk_dn_wit.py --p5e, Brownfield/DnExpandWitP5E.lean); the facts' values
  were read from the mirrors before this file (tools/dn_item5_nec.py, its output tools/dn_item5_nec.out).
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length (each witness meets it).
-/
import Brownfield.DnItem5
import Brownfield.DnExpandWitP5E

namespace Brownfield.DNV.Item5N
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH halts_not_diverges)

/-! ## The statement's pieces, at a closed witness (the message, dest's cells, the two bases, end, src, space) -/

/-- The message the specs read: base's first `en` cells. -/
abbrev msgW (msg : List Int) (bB en : Int) : List Int := msgOf bB (SRW.byteAt bB msg) en

/-- `DnItem5`'s precondition at a witness: base holding the message, dest holding its cells. -/
abbrev PreW (msg destc : List Int) (bB bD : Int) : Assn :=
  RegionAt bB msg.length (SRW.byteAt bB msg) ∗ RegionAt bD destc.length (SRW.byteAt bD destc)

/-- `DnItem5`'s post at a witness, for an outcome `o`. -/
abbrev PostW (msg destc : List Int) (bB bD : Int) (o : Int × List Int) : Atom₂ → Assn :=
  PostDn bB bD msg.length destc.length (SRW.byteAt bB msg) (SRW.byteAt bD destc) o

/-- `DnItem5`'s conclusion at one argument tuple: both versions' total triples with the spec's post. -/
abbrev Item5At (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int) : Prop :=
  TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v1 en src space) base dest)
      (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space)) ∧
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v2 en src space) base dest)
      (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space))

/-- `Item5At` is `DnItem5`'s conclusion: `DnItem5` is Item5At under the hypotheses and the domain, by definition. -/
theorem dnItem5_def : Item5.DnItem5 = ∀ (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int),
    B1 Lb en src → SpaceOK Ld space → MsgLen en → Bytes base Lb fb →
    DNS.dnDom1 (msgOf base fb en) en src space → Item5At base dest Lb Ld fb gd en src space := rfl

/-- Every hypothesis of `DnItem5` but the domain, at a witness: its store meets the precondition and is well formed; B1,
  SpaceOK, MsgLen and Bytes. -/
abbrev HypAt (msg destc : List Int) (bB bD en src space : Int) : Prop :=
  PreW msg destc bB bD (DNR.wst2 msg destc bB bD) ∧ Store.WF (DNR.wst2 msg destc bB bD) ∧
    B1 msg.length en src ∧ SpaceOK destc.length space ∧ MsgLen en ∧ Bytes bB msg.length (SRW.byteAt bB msg)

/-- A witness OFF the domain where `DnItem5`'s conclusion FAILS: the hypotheses but the domain hold, the domain's two
  clauses read (ends, fits), v1.1.2's half holds, and `Item5At` is false. -/
abbrev OffAt (msg destc : List Int) (bB bD en src space : Int) (ends fits : Bool) : Prop :=
  HypAt msg destc bB bD en src space ∧
    DNS.dnEnds1 (msgW msg bB en) en src space = ends ∧ DNS.dnFits1 (msgW msg bB en) en src space = fits ∧
    TripleH (PreW msg destc bB bD) (DNR.eD (DNJ.e_v2 en src space) bB bD)
      (PostW msg destc bB bD (DNS.dnSpec (msgW msg bB en) en src space)) ∧
    ¬ Item5At bB bD msg.length destc.length (SRW.byteAt bB msg) (SRW.byteAt bD destc) en src space

/-! ## Three general lemmas -/

/-- The i32 a returned atom carries, read signed; `none` for any other atom. -/
def retI32 : Atom₂ → Option Int
  | .const (.bits .w32 x) => some x.toInt
  | _ => none

/-- A total triple and a partial one from the same start: the `ret` the total triple reaches meets BOTH posts, with one
  value. No determinism is used: one run, two posts. -/
theorem two_posts {P : Assn} {e : Tm₂} {Q1 Q2 : Atom₂ → Assn} (h1 : TripleH P e Q1) (h2 : Triple P e Q2)
    {σ : Store} (hP : P σ) (hwf : Store.WF σ) : ∃ v σ1 σ2, Q1 v σ1 ∧ Q2 v σ2 := by
  have hwf' : Store.WF (σ ⊎ Store.empty) := by rw [STU.union_empty]; exact hwf
  obtain ⟨a, σ', hs⟩ := h1.2 σ Store.empty hP (STU.disj_empty _) hwf'
  obtain ⟨v1, σ1, hv1, -, -, -, hQ1⟩ := (h1.1 σ Store.empty hP (STU.disj_empty _) hwf').2 a σ' hs
  obtain ⟨v2, σ2, hv2, -, -, -, hQ2⟩ := (h2 σ Store.empty hP (STU.disj_empty _) hwf').2 a σ' hs
  have h12 : v1 = v2 := Option.some.inj (hv1.symm.trans hv2)
  subst h12
  exact ⟨v1, σ1, σ2, hQ1, hQ2⟩

/-- A version that RETURNS `o1` (total) has no triple with the post of an outcome `o2` whose i32 differs. -/
theorem not_triple_of_val {P : Assn} {e : Tm₂} {base dest : Int} {Lb Ld : Nat} {fb gd : Int → Int}
    {o1 o2 : Int × List Int} {σ : Store} (h1 : TripleH P e (PostDn base dest Lb Ld fb gd o1)) (hP : P σ)
    (hwf : Store.WF σ)
    (hne : retI32 (.const (.bits .w32 (BitVec.ofInt 32 o1.1))) ≠ retI32 (.const (.bits .w32 (BitVec.ofInt 32 o2.1)))) :
    ¬ Triple P e (PostDn base dest Lb Ld fb gd o2) := by
  intro h2
  obtain ⟨v, σ1, σ2, hq1, hq2⟩ := two_posts h1 h2 hP hwf
  obtain ⟨e1, -⟩ := hq1
  obtain ⟨e2, -⟩ := hq2
  exact hne (congrArg retI32 (e1.symm.trans e2))

/-- An `OffAt` witness from its parts: v1.1.2's half is H3's `dn_total`; `Item5At` fails with v1.1.1's half. -/
theorem offAt_of {msg destc : List Int} {bB bD en src space : Int} {ends fits : Bool}
    (hH : HypAt msg destc bB bD en src space)
    (he : DNS.dnEnds1 (msgW msg bB en) en src space = ends) (hf : DNS.dnFits1 (msgW msg bB en) en src space = fits)
    (hv1 : ¬ TripleH (PreW msg destc bB bD) (DNR.eD (DNJ.e_v1 en src space) bB bD)
      (PostW msg destc bB bD (DNS.dnSpec (msgW msg bB en) en src space))) :
    OffAt msg destc bB bD en src space ends fits := by
  obtain ⟨hP, hW, hB, hS, hM, hby⟩ := hH
  exact ⟨⟨hP, hW, hB, hS, hM, hby⟩, he, hf,
    Tot.dn_total bB bD msg.length destc.length (SRW.byteAt bB msg) (SRW.byteAt bD destc) en src space hB hS hM hby,
    fun h => hv1 h.1⟩

/-! ## OVERFLOW at D1 (census T1: two labels, 8 bytes out, space 4) -/

/-- D1: COPY fails even at room = space (P5c's `dnFitsS1`, at the domain's fuel): the copy past dest's cells itself. -/
theorem fitsS1D1 : One.dnFitsS1 (msgW DNW.msgD1 DNW.bBD1 DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1 (DNS.dnBound DNW.endD1) = false := by
  decide +kernel

/-- v1.1.1 at D1 has no total triple, whatever the post: R's refutation (no partial triple) from DNR's precondition order. -/
theorem not_v1_D1 (Q : Atom₂ → Assn) :
    ¬ TripleH (PreW DNW.msgD1 DNW.destD1 DNW.bBD1 DNW.bDD1)
      (DNR.eD (DNJ.e_v1 DNW.endD1 DNW.srcD1 DNW.spaceD1) DNW.bBD1 DNW.bDD1) Q := by
  intro h
  exact DNR.v1_refuted_D1 Q (pre_conseq (P := PreW DNW.msgD1 DNW.destD1 DNW.bBD1 DNW.bDD1) (fun _ hσ => sep_comm hσ) h.1)

theorem off_overflow_D1 : OffAt DNW.msgD1 DNW.destD1 DNW.bBD1 DNW.bDD1 DNW.endD1 DNW.srcD1 DNW.spaceD1 true false :=
  offAt_of Brownfield.DNV.preD1 (by decide +kernel) (by decide +kernel) (not_v1_D1 _)

/-! ## CLAMP at D5 (census T4: 255 bytes out, space 300; a 256-byte message) -/

set_option maxRecDepth 200000 in
/-- D5: the witness store's two regions and well-formedness, from L2's op triples (DNR.pre2, as GreenDnJ's D2 and D4). -/
theorem storeD5 : DNR.P2 DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5 (DNR.wst2 DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5) ∧
    Store.WF (DNR.wst2 DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5) :=
  DNR.pre2 _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
theorem preD5 : HypAt DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5 DNW.endD5 DNW.srcD5 DNW.spaceD5 :=
  ⟨sep_comm storeD5.1, storeD5.2, by decide +kernel, by decide +kernel, by decide +kernel,
    bytes_of_nat _ _ _ (by decide +kernel)⟩

set_option maxRecDepth 200000 in
/-- D5: the specs' message is the witness's bytes. -/
theorem msgD5_eq : msgW DNW.msgD5 DNW.bBD5 DNW.endD5 = DNW.msgD5 := by decide +kernel

/-- v1.1.1's spec outcome at D5, at the domain's fuel `dnBound end` (`spec1D5` shows it ends there). -/
def r5 : Int × List Int := (DNS.dnSpec1 DNW.msgD5 DNW.endD5 DNW.srcD5 DNW.spaceD5 (DNS.dnBound DNW.endD5)).getD (0, [])

set_option maxRecDepth 200000 in
theorem spec1D5 :
    DNS.dnSpec1 (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5 (DNS.dnBound DNW.endD5) = some r5 := by
  rw [msgD5_eq]; decide +kernel

set_option maxRecDepth 200000 in
/-- D5: COPY holds at room = space (P5c's hypothesis) at the domain's fuel: with END, D5 is IN the domain were its room
  space rather than min(space, 254). -/
theorem fitsS5 : One.dnFitsS1 (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5 (DNS.dnBound DNW.endD5) = true := by
  rw [msgD5_eq]; decide +kernel

set_option maxRecDepth 200000 in
theorem r5_val : r5.1 = 256 := by decide +kernel

set_option maxRecDepth 200000 in
theorem specD5 : (DNS.dnSpec (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5).1 = -1 := by
  rw [msgD5_eq]; decide +kernel

set_option maxRecDepth 200000 in
/-- D5: END holds (v1.1.1 ends within the bound). -/
theorem endsD5 : DNS.dnEnds1 (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5 = true := by
  rw [msgD5_eq]; decide +kernel

set_option maxRecDepth 200000 in
/-- D5: COPY fails at min(space, 254). -/
theorem fits1D5 : DNS.dnFits1 (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5 = false := by
  rw [msgD5_eq]; decide +kernel

/-- **v1.1.1 RETURNS `r5` at D5, total** (P5c's `dn1_claim` at fuel `dnBound end`; `r5_val`: the value is 256). -/
theorem v1_D5 : TripleH (PreW DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5)
    (DNR.eD (DNJ.e_v1 DNW.endD5 DNW.srcD5 DNW.spaceD5) DNW.bBD5 DNW.bDD5) (PostW DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5 r5) := by
  obtain ⟨-, -, hB, hS, hM, hby⟩ := preD5
  exact One.dn1_claim _ _ _ _ _ _ _ _ _ _ _ hB hS hM hby spec1D5 fitsS5

/-- D5: v1.1.1's value and the spec's are different i32s (256, −1). -/
theorem ne5 : retI32 (.const (.bits .w32 (BitVec.ofInt 32 r5.1))) ≠
    retI32 (.const (.bits .w32 (BitVec.ofInt 32 (DNS.dnSpec (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5).1))) := by
  rw [r5_val, specD5]; decide +kernel

theorem not_v1_D5 : ¬ TripleH (PreW DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5)
    (DNR.eD (DNJ.e_v1 DNW.endD5 DNW.srcD5 DNW.spaceD5) DNW.bBD5 DNW.bDD5)
    (PostW DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5
      (DNS.dnSpec (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5)) :=
  fun h => not_triple_of_val v1_D5 preD5.1 preD5.2.1 ne5 h.1

theorem off_clamp_D5 : OffAt DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5 DNW.endD5 DNW.srcD5 DNW.spaceD5 true false :=
  offAt_of preD5 endsD5 fits1D5 not_v1_D5

/-! ## BOUND at D6 (census T11: a pointer into itself, then "a") -/

theorem storeD6 : DNR.P2 DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6 (DNR.wst2 DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6) ∧
    Store.WF (DNR.wst2 DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6) :=
  DNR.pre2 _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem preD6 : HypAt DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6 DNW.endD6 DNW.srcD6 DNW.spaceD6 :=
  ⟨sep_comm storeD6.1, storeD6.2, by decide +kernel, by decide +kernel, by decide +kernel,
    bytes_of_nat _ _ _ (by decide +kernel)⟩

/-- v1.1.1's spec outcome at D6, at fuel end (`spec1D6` shows it ends there, after the bound). -/
def r6 : Int × List Int := (DNS.dnSpec1 DNW.msgD6 DNW.endD6 DNW.srcD6 DNW.spaceD6 DNW.endD6.toNat).getD (0, [])

theorem spec1D6 :
    DNS.dnSpec1 (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6 DNW.endD6.toNat = some r6 := by
  decide +kernel

theorem fitsS6 : One.dnFitsS1 (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6 DNW.endD6.toNat = true := by
  decide +kernel

theorem r6_val : r6.1 = 2 := by decide +kernel

theorem specD6 : (DNS.dnSpec (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6).1 = -1 := by
  decide +kernel

/-- D6: END fails (v1.1.1 does not end within the bound). -/
theorem endsD6 : DNS.dnEnds1 (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6 = false := by
  decide +kernel

/-- D6: COPY holds. -/
theorem fits1D6 : DNS.dnFits1 (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6 = true := by
  decide +kernel

/-- **v1.1.1 RETURNS `r6` at D6, total** (P5c's `dn1_claim` at fuel end; `r6_val`: the value is 2). -/
theorem v1_D6 : TripleH (PreW DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6)
    (DNR.eD (DNJ.e_v1 DNW.endD6 DNW.srcD6 DNW.spaceD6) DNW.bBD6 DNW.bDD6) (PostW DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6 r6) := by
  obtain ⟨-, -, hB, hS, hM, hby⟩ := preD6
  exact One.dn1_claim _ _ _ _ _ _ _ _ _ _ _ hB hS hM hby spec1D6 fitsS6

/-- D6: v1.1.1's value and the spec's are different i32s (2, −1). -/
theorem ne6 : retI32 (.const (.bits .w32 (BitVec.ofInt 32 r6.1))) ≠
    retI32 (.const (.bits .w32 (BitVec.ofInt 32 (DNS.dnSpec (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6).1))) := by
  rw [r6_val, specD6]; decide +kernel

theorem not_v1_D6 : ¬ TripleH (PreW DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6)
    (DNR.eD (DNJ.e_v1 DNW.endD6 DNW.srcD6 DNW.spaceD6) DNW.bBD6 DNW.bDD6)
    (PostW DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6
      (DNS.dnSpec (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6)) :=
  fun h => not_triple_of_val v1_D6 preD6.1 preD6.2.1 ne6 h.1

theorem off_bound_D6 : OffAt DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6 DNW.endD6 DNW.srcD6 DNW.spaceD6 false true :=
  offAt_of preD6 endsD6 fits1D6 not_v1_D6

/-! ## HANG at D3 (census T2: a compression pointer to itself) -/

/-- v1.1.1 at D3 has no total triple, whatever the post: its ⟶₂ run never stops (DNH), and a total triple's run returns. -/
theorem not_v1_D3 (Q : Atom₂ → Assn) :
    ¬ TripleH (PreW DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3)
      (DNR.eD (DNJ.e_v1 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3) Q := by
  intro h
  have h' := halts_not_diverges h (σf := Store.empty) Brownfield.DNV.preD3.1 (STU.disj_empty _)
    (by rw [STU.union_empty]; exact Brownfield.DNV.preD3.2.1)
  rw [STU.union_empty] at h'
  exact h' DNH.v1_diverges_D3.2.2

theorem off_hang_D3 : OffAt DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3 DNW.endD3 DNW.srcD3 DNW.spaceD3 false true :=
  offAt_of Brownfield.DNV.preD3 (by decide +kernel) (by decide +kernel) (not_v1_D3 _)

/-! ## The claim -/

/-- ROW 860 P5e's CLAIM: each part of P5d's domain is necessary. At four closed witnesses, every hypothesis of `DnItem5` but
  the domain holds, v1.1.2's half holds, and `DnItem5`'s conclusion FAILS:
  OVERFLOW (D1): END holds, COPY fails even at room = space; v1.1.1 has no total triple, whatever the post.
  CLAMP (D5): END holds, COPY fails at min(space, 254) but holds at space (both at the domain's fuel); v1.1.1 RETURNS
    256; the spec's value is −1.
  BOUND (D6): COPY holds, END fails, yet v1.1.1 ends at fuel end and RETURNS 2; the spec's value is −1.
  HANG (D3): COPY holds, END fails; v1.1.1's run never stops, so it has no total triple, whatever the post. -/
def DnItem5Nec : Prop :=
  (OffAt DNW.msgD1 DNW.destD1 DNW.bBD1 DNW.bDD1 DNW.endD1 DNW.srcD1 DNW.spaceD1 true false ∧
    One.dnFitsS1 (msgW DNW.msgD1 DNW.bBD1 DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1 (DNS.dnBound DNW.endD1) = false ∧
    ∀ Q, ¬ TripleH (PreW DNW.msgD1 DNW.destD1 DNW.bBD1 DNW.bDD1)
      (DNR.eD (DNJ.e_v1 DNW.endD1 DNW.srcD1 DNW.spaceD1) DNW.bBD1 DNW.bDD1) Q) ∧
  (OffAt DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5 DNW.endD5 DNW.srcD5 DNW.spaceD5 true false ∧
    One.dnFitsS1 (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5 (DNS.dnBound DNW.endD5) = true ∧
    (∃ r : Int × List Int, r.1 = 256 ∧ TripleH (PreW DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5)
      (DNR.eD (DNJ.e_v1 DNW.endD5 DNW.srcD5 DNW.spaceD5) DNW.bBD5 DNW.bDD5) (PostW DNW.msgD5 DNW.destD5 DNW.bBD5 DNW.bDD5 r)) ∧
    (DNS.dnSpec (msgW DNW.msgD5 DNW.bBD5 DNW.endD5) DNW.endD5 DNW.srcD5 DNW.spaceD5).1 = -1) ∧
  (OffAt DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6 DNW.endD6 DNW.srcD6 DNW.spaceD6 false true ∧
    (∃ r : Int × List Int,
      DNS.dnSpec1 (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6 DNW.endD6.toNat = some r ∧ r.1 = 2 ∧
      TripleH (PreW DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6)
        (DNR.eD (DNJ.e_v1 DNW.endD6 DNW.srcD6 DNW.spaceD6) DNW.bBD6 DNW.bDD6) (PostW DNW.msgD6 DNW.destD6 DNW.bBD6 DNW.bDD6 r)) ∧
    (DNS.dnSpec (msgW DNW.msgD6 DNW.bBD6 DNW.endD6) DNW.endD6 DNW.srcD6 DNW.spaceD6).1 = -1) ∧
  (OffAt DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3 DNW.endD3 DNW.srcD3 DNW.spaceD3 false true ∧
    (∀ S, Steps₂ (DNR.eD (DNJ.e_v1 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3,
        DNR.wst2 DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3) S → ∃ S', Step₂ S S') ∧
    ∀ Q, ¬ TripleH (PreW DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3)
      (DNR.eD (DNJ.e_v1 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3) Q)

theorem dn_item5_nec : DnItem5Nec := by
  unfold DnItem5Nec
  exact ⟨⟨off_overflow_D1, fitsS1D1, not_v1_D1⟩,
    ⟨off_clamp_D5, fitsS5, ⟨r5, r5_val, v1_D5⟩, specD5⟩,
    ⟨off_bound_D6, ⟨r6, spec1D6, r6_val, v1_D6⟩, specD6⟩,
    ⟨off_hang_D3, DNH.v1_diverges_D3.2.2, not_v1_D3⟩⟩

end Brownfield.DNV.Item5N

#print axioms Brownfield.DNV.Item5N.dnItem5_def
#print axioms Brownfield.DNV.Item5N.two_posts
#print axioms Brownfield.DNV.Item5N.not_triple_of_val
#print axioms Brownfield.DNV.Item5N.offAt_of
#print axioms Brownfield.DNV.Item5N.off_overflow_D1
#print axioms Brownfield.DNV.Item5N.v1_D5
#print axioms Brownfield.DNV.Item5N.off_clamp_D5
#print axioms Brownfield.DNV.Item5N.v1_D6
#print axioms Brownfield.DNV.Item5N.off_bound_D6
#print axioms Brownfield.DNV.Item5N.off_hang_D3
#print axioms Brownfield.DNV.Item5N.dn_item5_nec
