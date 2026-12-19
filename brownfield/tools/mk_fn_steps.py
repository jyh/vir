"""mk_psteps.py BROWNFIELD: writes Brownfield/ParamsSteps.lean and Brownfield/S2B/FnCvSteps.lean; binders and statements are ParamsX86.lean's and S2B/FnCv.lean's own text."""
import sys
B = sys.argv[1] + '/Brownfield'
read = lambda p: open(f'{B}/{p}', encoding='utf-8').read()


def once(t, *ps):
    for a, b in ps:
        assert t.count(a) == 1, (t.count(a), a[:90])
        t = t.replace(a, b)
    return t


t = read('ParamsX86.lean')
i = t.index('theorem compile_x86_mem_fn ')
st = t[i:t.index(' := by\n', i)]
cut = st.index("    ∀ a σ' w, Steps₂")
st = once(st[:cut], ('compile_x86_mem_fn', 'compile_x86_steps_fn'), ('{A E F n : Nat}', '{N : Nat} (hB : NS.Cheap (optT (lower2T Γ₀ e []).2) N (.run (optC (lower2T Γ₀ e []).1) ρw₀ [], m))\n    {A E F n : Nat}')) + '''    ∀ a σ' w, Steps₂ (instL 0 vs e, σ) (.ret a, σ') → Atom.eval a = some w → ∃ mm, mm ≤ N + 3 ∧
      ∃ ws m', R3 C p L (.done ws, m') (runP p mm s) ∧ VIRC.B.VRel (lower2T Γ₀ e []).2 lay σ' τ (valOf w) ws ∧
        Layout σ' lay ∧ MemRel lay σ' m' ∧ σ'.R = σ.R'''
j = t.index(' := by\n', i) + 7
pf = t[j:t.index('\n/-- **G for P**', j)]
pf = once(pf, ('  obtain ⟨t₁, hnew, hend⟩ := rel_run hopt hrel\n  cases hend\n  obtain ⟨t, hc⟩ := wc_of_wn hnew\n',
               '  obtain ⟨t, ht, hct⟩ := hB _ _ hopt\n  obtain ⟨t₁, hc, hend⟩ := rel_wc hct hrel\n  cases hend\n'),
          ('  rw [← hT\', ← hPin] at cond hopt\n', '  rw [← hT\', ← hPin] at cond hopt hB\n'),
          ("    ⟨mm, -, hR⟩ | ⟨j, Wr, hW, hr⟩\n  · exact ⟨mm, .inl ⟨ws, m', hR, hv, hl', hm', hR'⟩⟩\n", "    ⟨mm, hmm, hR⟩ | ⟨j, Wr, hW, hr⟩\n  · exact ⟨mm, by omega, ws, m', hR, hv, hl', hm', hR'⟩\n"))
GEN = '''/-
  STATUS-vir row 999 (PREDICTIONS-PARAMS-STEPS): A NUMBER OF STEPS FOR A PROGRAM THAT TAKES ITS ARGUMENTS FROM THE CALLER. GENERIC: names no program.
  - `cost_inC`: a step of P costs what it costs with the words put in: a read of n words and an immediate of n words take 2 n instructions each;
  - `rel_wc`: so a priced run of the one is a priced run of the other, at the same price;
  - `compile_x86_steps_fn`: `compile_x86_mem_fn` with a number, from a bound on the word runs of the program that has the words in its code.
-/
import Brownfield.ParamsX86

namespace Brownfield.PA
open VIRC VIRL1 VIRL2 X86 S3 K7 Brownfield.FR

theorem wid_inO {xs : List W} {d : Nat} : ∀ o : WOpd, okO xs.length d o = true → wid (inO xs d o) = wid o
  | .slice off len, h => by
    simp only [okO, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h1 : off + len ≤ d
    · simp only [inO, if_pos h1]
    · obtain ⟨h2, h3⟩ := h.resolve_left h1
      simp only [inO, if_neg h1, wid, List.length_take, List.length_drop]; omega
  | .imm _, _ | .arith _ _ _, _ | .bnot _, _ => rfl
  | .cat a b, h => by simp only [okO, Bool.and_eq_true] at h; simp only [inO, wid, wid_inO a h.1, wid_inO b h.2]
  | .take _ a, h => by simp only [inO, wid, wid_inO a h]
  | .drop _ a, h => by simp only [inO, wid, wid_inO a h]
  | .tag _ _ a, h => by simp only [inO, wid, wid_inO a h]

theorem ecost_inO {xs : List W} {d : Nat} : ∀ o : WOpd, okO xs.length d o = true → ecost (inO xs d o) = ecost o
  | .slice off len, h => by
    have hw := wid_inO (xs := xs) (d := d) (.slice off len) h
    by_cases h1 : off + len ≤ d
    · simp only [inO, if_pos h1]
    · simp only [inO, if_neg h1, wid] at hw ⊢
      simp only [ecost, hw]
  | .imm _, _ => rfl
  | .arith _ a b, h => by simp only [okO, Bool.and_eq_true] at h; simp only [inO, ecost, ecost_inO a h.1, ecost_inO b h.2]
  | .bnot a, h => by simp only [inO, ecost, ecost_inO a h]
  | .cat a b, h => by simp only [okO, Bool.and_eq_true] at h; simp only [inO, ecost, ecost_inO a h.1, ecost_inO b h.2]
  | .take _ a, h => by simp only [inO, ecost, ecost_inO a h]
  | .drop _ a, h => by simp only [inO, ecost, ecost_inO a h, wid_inO a h]
  | .tag _ _ a, h => by simp only [inO, ecost, ecost_inO a h]

theorem ecost_inL {xs : List W} {d : Nat} : ∀ os : List WOpd, os.all (okO xs.length d) = true → ecost (catOf (os.map (inO xs d))) = ecost (catOf os)
  | [], _ => rfl
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, catOf, ecost, ecost_inO o h.1, ecost_inL os h.2]

/-- **cost_inC.** -/
theorem cost_inC {xs : List W} (nt : Nat) {d : Nat} {c : WCode} (h : okC xs.length d c = true) : NS.cost nt (inC xs d c) = NS.cost nt c := by
  cases c <;> simp only [okC, Bool.and_eq_true] at h <;> simp only [inC, NS.cost, scost, appCost]
  case ret o => rw [ecost_inO o h, wid_inO o h]
  case load off i k => rw [ecost_inO i h.1.2]
  case store off i v k => rw [ecost_inO i h.1.1.2, ecost_inO v h.1.2]
  case app f x => rw [ecost_inO f h.1, ecost_inO x h.2, wid_inO x h.2]
  case ite o a b => rw [ecost_inO o h.1.1]
  case case o n₁ n₂ a b => rw [ecost_inO o h.1.1.1.1, wid_inO o h.1.1.1.1]
  case mop q os k => rw [ecost_inL os h.1]

/-- **rel_wc.** A priced run from the first of two related states is one from the second, at the same price. -/
theorem rel_wc {tbl : Table} {xs : List W} {n : Nat} {W W₁ : WSt × WMem} (h : NS.WC tbl n W W₁) : ∀ {t : WSt}, Rel xs W.1 t →
    ∃ t₁, NS.WC tbl n (t, W.2) (t₁, W₁.2) ∧ Rel xs W₁.1 t₁ := by
  induction h with
  | refl W => exact fun hr => ⟨_, .refl _, hr⟩
  | @step n c ρ k m W' W₁ hs _ ih =>
    intro t hr
    obtain ⟨c', ρ', k', rfl, hc⟩ : ∃ c' ρ' k', t = .run c' ρ' k' ∧ NS.cost tbl.length c = NS.cost tbl.length c' := by
      cases hr with
      | same => exact ⟨_, _, _, rfl, rfl⟩
      | run _ hok _ _ => exact ⟨_, _, _, rfl, cost_inC _ hok⟩
    rcases rel_step (tbl := tbl) hr m with ⟨h1, -⟩ | ⟨s', t', m', h1, h2, h3⟩
    · cases h1.symm.trans hs
    · cases h1.symm.trans hs
      obtain ⟨t₁, g1, g2⟩ := ih h3
      exact ⟨t₁, hc ▸ .step h2 g1, g2⟩

/-- **G_mem for P, with a number.** N bounds the price of every word run of the program that has the words in its code; the machine takes at most 3 steps more. -/
''' + st + ' := by\n' + pf + '''
end Brownfield.PA

#print axioms Brownfield.PA.cost_inC
#print axioms Brownfield.PA.compile_x86_steps_fn
'''
open(f'{B}/ParamsSteps.lean', 'w', encoding='utf-8').write(GEN)

f = read('S2B/FnCv.lean')
i = f.index('theorem crc32_x86_fn ')
s = f[i:f.index(' := by\n', i)]
s = once(s, ('theorem crc32_x86_fn ', 'theorem crc32_x86_fn_steps '), ("∃ σ' mm, (∃ ws m'", "∃ σ' mm, mm ≤ 3458 + 296 * (BitVec.ofInt 64 len).toNat ∧ (∃ ws m'"))
p = f[f.index(' := by\n', i) + 7:f.index('end Brownfield.S2BX', i)]
halts = p[:p.index('  have H : ')]
g = p[p.index('    have hB : '):p.index('    exact ⟨mm, h⟩\n')]
g = '\n'.join(l[2:] if l.startswith('    ') else l for l in g.split('\n'))
g = once(g, ('obtain ⟨mm, h⟩ := PA.compile_x86_noovf_fn (hT\'', 'obtain ⟨mm, hmm, ws, m\', hR, hv, -⟩ := PA.compile_x86_steps_fn (hB := f_cheap crc len _ rfl _) (hT\''), ('.1] at h\n', '.1] at hv\n'))
ops = '\n'.join(l for l in f[:i].split('\n') if l.startswith('open '))
CV = f'''/-
  STATUS-vir row 999 (PREDICTIONS-PARAMS-STEPS): the ONE program of crc32_z answers within 3458 + 296 * len steps of the x86 model, for every crc and len that the premises admit.
  `crc32_x86_fn`'s statement with the number in it, written by a script from that one. The bound on the word runs is `f_cheap`, row 994's, unchanged.
-/
import Brownfield.ParamsSteps
import Brownfield.S2B.FnCv
import Brownfield.S2B.X86CvFast

namespace Brownfield.S2BX
{ops}

/-- **crc32_x86_fn_steps.** -/
{s} := by
{halts}{g}  exact ⟨σ', mm, by omega, ws, m', hR, hv⟩

end Brownfield.S2BX

#print axioms Brownfield.S2BX.crc32_x86_fn_steps
'''
open(f'{B}/S2B/FnCvSteps.lean', 'w', encoding='utf-8').write(CV)
print('ok')
