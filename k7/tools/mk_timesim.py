#!/usr/bin/env python3
"""mk_timesim.py: write k7/K7/TimeSim.lean from the simulation lemmas of s3/S3/ (s4/PREDICTIONS-S4-DEFLATE-TIME.md, step 1).

usage: mk_timesim.py ROOT OUT [--report]

ROOT is the top of the checkout. Each lemma whose machine step count is hidden behind "for some n" is copied with its count bounded in the statement.
A copy is made by anchored replacements; each has the number of places it must match, and a wrong number stops the script. `--report` prints, per
lemma, the source, the lines, and the lines that differ. Nothing in s3/ is edited.
"""
import re, sys

ROOT, OUT = sys.argv[1], sys.argv[2]
SRC = {}


def lemma(path, name):
    if path not in SRC:
        SRC[path] = open(f'{ROOT}/s3/S3/{path}.lean', encoding='utf-8').read()
    src = SRC[path]
    m = re.search(r'(?m)^theorem ' + re.escape(name) + r'\b', src)
    if not m or len(re.findall(r'(?m)^theorem ' + re.escape(name) + r'\b', src)) != 1:
        sys.exit(f'{path}: theorem {name} not found once')
    end = re.search(r'\n(?=(?:/--|/-!|theorem |def |abbrev |structure |inductive |set_option |end ))', src[m.end():])
    text = src[m.start():m.end() + end.start()].rstrip() + '\n'
    return text, src[:m.start()].count('\n') + 1


def edit(text, name, edits):
    for pat, rep, want in edits:
        if isinstance(pat, str):
            n = text.count(pat); new = text.replace(pat, rep)
        else:
            new, n = pat.subn(rep, text)
        if n != want:
            sys.exit(f'{name}: {pat!r} matches {n} times, not {want}')
        text = new
    return text


R = re.compile
TWINS = ['arith_run', 'evalTo_run', 'sim_ite', 'case_arm', 'sim_case', 'sim_load', 'sim_store', 'dispatch_run', 'entry_run', 'sim_app',
         'sim_letE', 'sim_ret_nil', 'loop_run', 'sim_ret_cons', 'sim_ret']

# what every copy gets: the names of the other copies, and the bound that an unpacked run carries
def common(text):
    for t in TWINS:
        text = re.sub(r'(?<![\w.])' + t + r'(?![\w])', t + '_t', text)
    text = re.sub(r'\bEvalPost\b', 'EvalPost_t', text)
    text = re.sub(r'⟨n(\d), u(\d), hr\1,', r'⟨n\1, u\2, hr\1, hl\1,', text)
    return text


POS = '∃ n, 0 < n ∧ (R3 C p L W\' (runP p n s) ∨'
def bounded(b):
    return (POS, f'∃ n, 0 < n ∧ ((n ≤ {b} ∧ R3 C p L W\' (runP p n s)) ∨', 1)
INL = lambda n: (R(r'Or\.inl (?=\(|\?_)'), 'inlT (by omega) ', n)
EV = 'by simp only [ecost] <;> omega, '

# sim_store has 600000 in its source too; the bounds add a few calls of omega to each
BEATS = {'sim_load': 400000, 'sim_store': 800000}

SPEC = [
    ('Sim3', 'arith_run', [
        ('∃ n u, runP p n s = u ∧ u.stopped', '∃ n u, runP p n s = u ∧ n ≤ acost op ∧ u.stopped', 2),
        (R(r'exact ⟨((?:\d)(?: \+ \d)*), u, h1, h2,'), r'exact ⟨\1, u, h1, by decide, h2,', 12)]),
    ('Sim3', 'evalTo_run', [
        ('exact ⟨2 * len, u, h1, h2,', 'exact ⟨2 * len, u, h1, le_refl _, h2,', 1),
        ('refine ⟨2 * ws.length, u, h1, h2,', 'refine ⟨2 * ws.length, u, h1, le_refl _, h2,', 1),
        ('obtain ⟨k, u, h1, h2, h3, h4, h5⟩ := IH', 'obtain ⟨k, u, h1, hl, h2, h3, h4, h5⟩ := IH', 1),
        ('refine ⟨k, u, h1, h2, by', 'refine ⟨k, u, h1, hl, h2, by', 1),
        (R(r'exact (IHa?)$', re.M), r'exact le_post \1 (by simp only [ecost] <;> omega)', 5),
        (R(r'(by rw \[runP_add[^\]]*\], )(hs\d)'), r'\1' + EV + r'\2', 8),
        ('exact ⟨n1, u1, hr1, hl1, hs1, hrip1, frame_weaken', 'exact ⟨n1, u1, hr1, ' + EV + 'hs1, hrip1, frame_weaken', 1)]),
    ('Sim3', 'sim_ite', [
        ("∃ n, 0 < n ∧ R3 C p L W' (runP p n s)", "∃ n, (0 < n ∧ n ≤ ecost o + 5) ∧ R3 C p L W' (runP p n s)", 1)]),
    ('Sim3', 'case_arm', [
        ("∃ n, (R3 C p L (.run c' (ws' ++ ρ) k, wm) (runP p n u)) ∨", "∃ n, (n ≤ 6 + 2 * ws'.length ∧ R3 C p L (.run c' (ws' ++ ρ) k, wm) (runP p n u)) ∨", 1),
        INL(1)]),
    ('Sim3', 'sim_case', [
        bounded('ecost o + 11 + 2 * wid o'),
        INL(1),
        (R(r'exact Or\.inl h$', re.M), 'exact Or.inl ⟨by have := h.1; simp only [List.length_take] at this; omega, h.2⟩', 2)]),
    ('Sim3', 'sim_load', [bounded('ecost idx + 16'), INL(5)]),
    ('Sim3', 'sim_store', [bounded('ecost idx + ecost v + 20'), INL(6)]),
    ('SimApp', 'dispatch_run', [
        ('∃ m u rest, runP p m v = u ∧ u.stopped', '∃ m u rest, runP p m v = u ∧ m ≤ 2 * d + 2 ∧ u.stopped', 1),
        ("fuel' (i + 1), rfl, by rw [e2]; exact h1,", "fuel' (i + 1), rfl, by omega, by rw [e2]; exact h1,", 1),
        ('obtain ⟨m, u, rest, hr, hus,', 'obtain ⟨m, u, rest, hr, hl, hus,', 1),
        ('by rw [runP_add]; exact hr, hus,', 'by rw [runP_add]; exact hr, by omega, hus,', 1)]),
    ('SimApp', 'entry_run', [
        ('∃ m u, runP p m s = u ∧ u.stopped', '∃ m u, runP p m s = u ∧ m ≤ 2 * wx + 8 ∧ u.stopped', 1),
        ('stepP p u3, ?_, by rw [e4]; exact hs3,', 'stepP p u3, ?_, by omega, by rw [e4]; exact hs3,', 1),
        ('stepP p u4, ?_, by rw [e5]; exact h4,', 'stepP p u4, ?_, by omega, by rw [e5]; exact h4,', 1)]),
    ('SimApp', 'sim_app', [
        bounded('ecost x + ecost f + 2 * C.tblLen + 2 * wid x + 10'), INL(3),
        ('obtain ⟨m3, u5, rest, hr5, hs5\',', 'obtain ⟨m3, u5, rest, hr5, hl5, hs5\',', 1),
        ('obtain ⟨m4, u6, hr6, hs6,', 'obtain ⟨m4, u6, hr6, hl6, hs6,', 1)]),
    ('SimLet', 'sim_letE', [bounded('7'), INL(1)]),
    ('SimRet', 'sim_ret_nil', [
        ("∃ n, 0 < n ∧ R3 C p L W' (runP p n s)", "∃ n, (0 < n ∧ n ≤ ecost o + 6) ∧ R3 C p L W' (runP p n s)", 1)]),
    ('SimRet', 'loop_run', [
        ('∃ m u, runP p m v = u ∧ u.stopped', '∃ m u, runP p m v = u ∧ m ≤ 6 * d + 2 ∧ u.stopped', 1),
        ('refine ⟨2, stepP p v1, rfl, by rw [e2]', 'refine ⟨2, stepP p v1, rfl, by omega, by rw [e2]', 1),
        ('obtain ⟨m, u, hr, hus,', 'obtain ⟨m, u, hr, hl, hus,', 1),
        ('by rw [runP_add]; exact hr, hus,', 'by rw [runP_add]; exact hr, by omega, hus,', 1)]),
    ('SimRet', 'sim_ret_cons', [
        bounded('ecost o + 13 + 6 * wid o'), INL(2),
        ('obtain ⟨m, u6, hr6, hs6,', 'obtain ⟨m, u6, hr6, hl6, hs6,', 1)]),
    ('SimRet', 'sim_ret', [
        bounded('ecost o + 13 + 6 * wid o'),
        ('exact ⟨n, hn, Or.inl h⟩', 'exact ⟨n, hn.1, Or.inl ⟨by omega, h⟩⟩', 1)]),
]

HEAD = '''/-
  O95, STATUS-vir 982 (s4/PREDICTIONS-S4-DEFLATE-TIME.md, step 1): the simulation lemmas of s3/S3/ with their machine step counts bounded in the
  statements. GENERATED by k7/tools/mk_timesim.py from s3/S3/{Sim3,SimApp,SimLet,SimRet}.lean by anchored replacements: do not edit it. Each copy
  has its source's name with `_t`. Nothing in s3/ is edited. `sim_step_t` covers every code form that `timed` names; the fixed-width form `mop`
  is not one.
-/
import S3.Step3

namespace K7
open VIRC S3 X86

/-! ## What a step costs, from its code alone -/

/-- The machine steps of one arithmetic block (`arithCode`), overflow aside. -/
def acost : AOp → Nat
  | .lt | .le | .eq => 6
  | .band | .bor => 4
  | _ => 5

/-- The machine steps of an operand's code (`evalTo`). -/
def ecost : WOpd → Nat
  | .slice _ len => 2 * len
  | .imm ws => 2 * ws.length
  | .arith op a b => ecost a + ecost b + acost op
  | .bnot a => ecost a + 4
  | .cat a b => ecost a + ecost b
  | .take _ a => ecost a
  | .drop n a => ecost a + 2 * (wid a - n)
  | .tag _ pad a => ecost a + 3 + pad

/-- A call into a table of nt entries. -/
def appCost (nt : Nat) : WCode → Nat
  | .app f x => ecost x + ecost f + 2 * nt + 2 * wid x + 10
  | _ => 0

/-- The machine steps of one word step, at most. -/
def scost (nt : Nat) : WCode → Nat
  | .ret o => ecost o + 13 + 6 * wid o
  | .letE _ _ => 7
  | .load _ idx _ => ecost idx + 16
  | .store _ idx v _ => ecost idx + ecost v + 20
  | .ite o _ _ => ecost o + 5
  | .case o _ _ _ _ => ecost o + 11 + 2 * wid o
  | c => appCost nt c

def isApp : WCode → Bool
  | .app _ _ => true
  | _ => false

/-- The code forms whose step has a bound here: all but `mop`. -/
def timed : WCode → Bool
  | .ret _ | .letE _ _ | .load _ _ _ | .store _ _ _ _ | .ite _ _ _ | .case _ _ _ _ _ => true
  | c => isApp c

def EvalPost_t (C : Ctx3) (p : Program) (s : Cpu) (t : Nat) (o : WOpd) (ρ : List W) (N : Nat) : Prop :=
  match evalW ρ o with
  | .ok ws => ∃ n u, runP p n s = u ∧ n ≤ ecost o ∧ u.stopped = false ∧ u.rip = s.rip + BitVec.ofNat 64 (bytes C (evalTo C t o)) ∧
      WordsAt u.mem (s.regs.get .r14 + slot t) ws ∧ Frame s u t N
  | .ovf => ∃ n u, runP p n s = u ∧ n ≤ ecost o ∧ u.stopped = false ∧ u.rip = C.ovf ∧ Frame s u t N
  | .bad => True

theorem le_post {p : Program} {s : Cpu} {a b : Nat} {R : Cpu → Prop} (h : ∃ n u, runP p n s = u ∧ n ≤ a ∧ R u) (hab : a ≤ b) :
    ∃ n u, runP p n s = u ∧ n ≤ b ∧ R u := by
  obtain ⟨n, u, h1, h2, h3⟩ := h; exact ⟨n, u, h1, le_trans h2 hab, h3⟩

theorem inlT {A P Q : Prop} (h : A) (p : P) : (A ∧ P) ∨ Q := Or.inl ⟨h, p⟩

/-! ## The copies -/

'''

TAIL = '''/-! ## One word step -/

/-- **sim_step_t.** `S3.sim_step`, with at most `scost` machine steps when the successor is reached as an R3 state. -/
theorem sim_step_t {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {tbl : Table} (hT : TblOk C p tbl)
    {c : WCode} {ρ : List W} {k : List (WCode × List W)} {wm : WMem} {W' : WSt × WMem} {s : Cpu} (hc : timed c = true)
    (hR : R3 C p L (.run c ρ k, wm) s) (hok : StepOk L (.run c ρ k)) (hstep : stepW tbl (.run c ρ k, wm) = some W')
    (hnf : C.chk = false → W'.1 ≠ .fault) :
    ∃ n, 0 < n ∧ ((n ≤ scost tbl.length c ∧ R3 C p L W' (runP p n s)) ∨
      (ResExit L (runP p n s) ∧ Common L W'.2 (runP p n s) ∧ ResWhy L (.run c ρ k))) := by
  cases c
  case ret o =>
    simp only [StepOk] at hok
    obtain ⟨n, hn, h | ⟨h1, h2, h3⟩⟩ := sim_ret_t E hR hok hstep
    · exact ⟨n, hn, Or.inl h⟩
    · exact ⟨n, hn, Or.inr ⟨h1, h2, Or.inl (ret_resWhy hstep h3)⟩⟩
  case letE c₁ c₂ =>
    obtain ⟨n, hn, h | ⟨h1, h2, h3⟩⟩ := sim_letE_t E hR hstep
    · exact ⟨n, hn, Or.inl h⟩
    · exact ⟨n, hn, Or.inr ⟨h1, h2, Or.inr (by simpa only [StkOver, List.length_cons] using h3)⟩⟩
  case load off idx c =>
    simp only [StepOk] at hok
    obtain ⟨n, hn, h | ⟨h1, h2, h3⟩⟩ := sim_load_t E hR hok.1 hok.2 hstep hnf
    · exact ⟨n, hn, Or.inl h⟩
    · exact ⟨n, hn, Or.inr ⟨h1, by rw [stepW_load_mem hstep]; exact h2, Or.inl h3⟩⟩
  case store off idx v c =>
    simp only [StepOk] at hok
    obtain ⟨n, hn, h | ⟨h1, h2, h3⟩⟩ := sim_store_t E hR hok.1 hok.2.1 hok.2.2.1 hok.2.2.2 hstep hnf
    · exact ⟨n, hn, Or.inl h⟩
    · exact ⟨n, hn, Or.inr ⟨h1, h2, Or.inl h3⟩⟩
  case app f x =>
    simp only [StepOk] at hok
    obtain ⟨n, hn, h | ⟨h1, h2, h3⟩⟩ := sim_app_t E hT hR hok.1 hok.2 hstep
    · exact ⟨n, hn, Or.inl ⟨by rw [hT.len]; show _ ≤ ecost x + ecost f + 2 * C.tblLen + 2 * wid x + 10; exact h.1, h.2⟩⟩
    · exact ⟨n, hn, Or.inr ⟨h1, h2, Or.inl (app_resWhy hstep h3)⟩⟩
  case ite o c₁ c₂ =>
    simp only [StepOk] at hok
    obtain ⟨n, hn, h⟩ := sim_ite_t E hR hok hstep
    exact ⟨n, hn.1, Or.inl ⟨hn.2, h⟩⟩
  case case o n₁ n₂ c₁ c₂ =>
    simp only [StepOk] at hok
    obtain ⟨n, hn, h | ⟨h1, h2, m, hm, h3⟩⟩ := sim_case_t E hR hok hstep
    · exact ⟨n, hn, Or.inl h⟩
    · exact ⟨n, hn, Or.inr ⟨h1, by rw [stepW_case_mem hstep]; exact h2, Or.inl (envOver_mono h3 hm)⟩⟩
  all_goals simp [timed, isApp] at hc

end K7

#print axioms K7.sim_step_t
'''

out, rep = [HEAD], []
for path, name, edits in SPEC:
    text, line = lemma(path, name)
    new = edit(common(text), name, edits)
    a, b = text.split('\n'), new.split('\n')
    if len(a) != len(b):
        sys.exit(f'{name}: the copy has another number of lines')
    diff = sum(x != y for x, y in zip(a, b))
    rep.append((name, f'{path}.lean:{line}', len(a) - 1, diff))
    beats = f'set_option maxHeartbeats {BEATS[name]} in\n' if name in BEATS else ''
    out.append(f'-- {path}.lean:{line}, {len(a) - 1} lines, {diff} changed\n' + beats + new + '\n')
out.append(TAIL)
open(OUT, 'w', encoding='utf-8').write(''.join(out))
if '--report' in sys.argv:
    for r in rep:
        print('%-14s %-18s lines %4d changed %3d' % r)
print(f'TIMESIM lemmas {len(rep)} lines {sum(r[2] for r in rep)} changed {sum(r[3] for r in rep)}')
