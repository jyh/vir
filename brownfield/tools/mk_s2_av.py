#!/usr/bin/env python3
"""mk_s2_av.py — STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS): write StaticsAv, EnvAv and TransferAv from row 586's
StaticsUv, EnvUv and TransferUv, by COUNTED replacements, never retyped; and the pinned red StaticsAvMutL.

usage: python3 -I tools/mk_s2_av.py [--dry-run DIR]     (any cwd; paths are taken from this file's location)

Each replacement is (old, new, count): `old` must occur EXACTLY `count` times when it is applied (in order), or the tool refuses
(rc 2) and writes nothing. What is NEW text (adler's statements, one cap, the generic `envRel_cap1`) sits in a replacement's `new`
side, whole, where a reader sees it; every proof body is the template's after the renames. A residue check refuses D6's names or
prose left in any output. Outputs are opened 'x' (they must not exist); --dry-run DIR writes the four files into DIR instead.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')


def apply(name, s, reps):
    for old, new, cnt in reps:
        n = s.count(old)
        if n != cnt:
            raise SystemExit('mk_s2_av: REFUSED, %s: %r occurs %d times, not %d' % (name, old[:70], n, cnt))
        s = s.replace(old, new)
    return s


# ---------------------------------------------------------------- StaticsAv from StaticsUv
ST = [
    ("""  STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US1, US2): the static premises of S2B's `compile_refines_noovf` for
  D6's typed term `eTyU` (stage 1), and its link to the term the L2 proofs are about (`UV.eUv'`, stage 0b). strlcpy's StaticsSv,
  re-aimed: crc32's two `ofInt .w64` binds (size, k), and Γ₀ = [CAP_from, CAP_user_args].""",
     """  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS1, AS2): the static premises of S2B's `compile_refines_noovf` for
  adler32_z's typed term `eTyA` (stage 1), and its link to the term the L2 proofs are about (`AV.eAv'`, stage 0b). row 586's StaticsUv,
  re-aimed by tools/mk_s2_av.py: the same two `ofInt .w64` binds (adler, len), and ONE cap, Γ₀ = [CAP_buf].""", 1),
    ('import Brownfield.S2B.TypedUv', 'import Brownfield.S2B.TypedAv', 1),
    ('import Brownfield.GreenUnescD6Cv', 'import Brownfield.GreenAdlerCv', 1),
    ('It names no size or k.', 'It names no adler or len.', 1),
    ("""/-- US2: S2B's source instance and the L2 proofs' `eUv'` differ only in annotations. -/
theorem uv_link (size k fr ua : Int) :
    raiseT (lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k))) = UV.eUv' ua size fr k := rfl""",
     """/-- AS2: S2B's source instance and the L2 proofs' `eAv'` differ only in annotations. -/
theorem uv_link (adler len b : Int) :
    raiseT (lowerT (instL 0 [.const (.cap b)] (eTyA adler len))) = AV.eAv' adler b len := rfl""", 1),
    ('uvBody', 'avBody', 5),
    ('/-- US1: S2\'s constant-range test holds when size and k are in range. -/',
     '/-- AS1: S2\'s constant-range test holds when adler and len are in range. -/', 1),
    ('theorem uv_ok2 (size k : Int) (h1 : inRange size = true) (h2 : inRange k = true) : Tm.ok2 (eTyU size k) = true := by\n'
     '  show ((inRange size && true) && ((inRange k && true) && Tm.ok2 avBody)) = true',
     'theorem av_ok2 (adler len : Int) (h1 : inRange adler = true) (h2 : inRange len = true) : Tm.ok2 (eTyA adler len) = true := by\n'
     '  show ((inRange adler && true) && ((inRange len && true) && Tm.ok2 avBody)) = true', 1),
    ("/-- US1's control: a size out of range fails it. -/", "/-- AS1's control: an adler out of range fails it. -/", 1),
    ('/-- US2: the table\'s length does not depend on size or k … -/',
     '/-- AS2: the table\'s length does not depend on adler or len … -/', 1),
    ('(size k : Int)', '(adler len : Int)', 2),
    ('(eTyU size k)', '(eTyA adler len)', 2),
    ("""/-- US2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (from first). -/
theorem uv_good (fr ua : Int) : Good [.const (.cap fr), .const (.cap ua)] := by""",
     """/-- AS2: the one cap is a good value, for Γ₀'s one slot. -/
theorem uv_good (b : Int) : Good [.const (.cap b)] := by""", 1),
    ('rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩', 'rcases hw with rfl <;> exact ⟨rfl, rfl, rfl⟩', 1),
    ('theorem uv_hlen (fr ua : Int) : ([.const (.cap fr), .const (.cap ua)] : List Atom₂).length = Γu.length := rfl',
     'theorem uv_hlen (b : Int) : ([.const (.cap b)] : List Atom₂).length = Γu.length := rfl', 1),
    ('eTyU', 'eTyA', 3),
    ('Γu', 'Γa', 4),
    ('ctlU_', 'ctlA_', 2),
    ('uv_', 'av_', 11),
]

# ---------------------------------------------------------------- EnvAv from EnvUv (+ envRel_cap1, new, generic)
CAP1 = """/-- EnvRel for ONE cap parameter, at ANY table and layout (generic: names no program). EnvCv's `envRel_cap2` with its second
    `VRel.cap` dropped. -/
theorem envRel_cap1 {T : Table} {lay : Int → W} {σ : Store} {p : Int} {n : Nat} (hp : σ.R.lookup p = some n) :
    VIRC.B.EnvRel T lay σ [tcap] ([(Atom.const (.cap p) : Atom₂)].map valOf) [lay p, BitVec.ofNat 64 n] := by
  have h := VIRC.B.EnvRel.cons (T := T) (lay := lay) (VIRC.B.VRel.cap (T := T) (lay := lay) hp) .nil
  simpa [valOf, tcap] using h

"""
EN = [
    ("""  STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US4): three of S2B `compile_refines_noovf`'s four semantic premises for
  D6's typed instance, as strlcpy's EnvSv. `EnvRel` is two `VRel.cap`s by the generic `envRel_cap2` (from's cap first, Γ₀'s
  order); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).""",
     """  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS4): three of S2B `compile_refines_noovf`'s four semantic premises for
  adler32_z's typed instance, as row 586's EnvUv (tools/mk_s2_av.py). `EnvRel` is ONE `VRel.cap`, by the generic `envRel_cap1` below;
  `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).""", 1),
    ('import Brownfield.S2B.StaticsUv', 'import Brownfield.S2B.StaticsAv', 1),
    ('open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB\n\n',
     'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB\n\n' + CAP1, 1),
    ("""/-- **uv_compile_noovf.** D6's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `prod tbool tint` (the
    pointer). The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (from's cap fr first); `Layout`/`MemRel`
    are `loader_ok`'s. Open: `hsrc`. -/
theorem uv_compile_noovf (size k fr ua : Int) (Lf Lu : Nat) (σ : Store) (hsz : inRange size = true) (hk : inRange k = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hf : σ.R.lookup fr = some Lf) (hu : σ.R.lookup ua = some Lu)
    (hsrc : SrcInRange (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γu (eTyU size k) []).2 n
          (.run (lower2T Γu (eTyU size k) []).1 [scaleLay fr, BitVec.ofNat 64 Lf, scaleLay ua, BitVec.ofNat 64 Lu] [],
            scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γu (eTyU size k) []).2 scaleLay σ' uvTr (valOf w) ws := by""",
     """/-- **av_compile_noovf.** adler32_z's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every
    returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `bits 64`.
    The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap1` (buf's cap b); `Layout`/`MemRel` are `loader_ok`'s.
    Open: `hsrc`. -/
theorem av_compile_noovf (adler len b : Int) (Lb : Nat) (σ : Store) (ha : inRange adler = true) (hl : inRange len = true)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) (hb : σ.R.lookup b = some Lb)
    (hsrc : SrcInRange (instL 0 [.const (.cap b)] (eTyA adler len), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 [.const (.cap b)] (eTyA adler len), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γa (eTyA adler len) []).2 n
          (.run (lower2T Γa (eTyA adler len) []).1 [scaleLay b, BitVec.ofNat 64 Lb] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γa (eTyA adler len) []).2 scaleLay σ' avTr (valOf w) ws := by""", 1),
    ("""  exact VIRC.B.compile_refines_noovf Γu [true, true] (eTyU size k) uvTr [.const (.cap fr), .const (.cap ua)] _
    (uv_typedB size k) (uv_wfB size k) (uv_fnOk size k) (uv_ok2 size k hsz hk) (uv_hlen fr ua) (uv_good fr ua)
    (uv_hT size k) (envRel_cap2 hf hu) hL hM hsrc""",
     """  exact VIRC.B.compile_refines_noovf Γa [true] (eTyA adler len) avTr [.const (.cap b)] _
    (av_typedB adler len) (av_wfB adler len) (av_fnOk adler len) (av_ok2 adler len ha hl) (av_hlen b) (av_good b)
    (av_hT adler len) (envRel_cap1 hb) hL hM hsrc""", 1),
    ('#print axioms Brownfield.S2BE.uv_compile_noovf',
     '#print axioms Brownfield.S2BE.envRel_cap1\n#print axioms Brownfield.S2BE.av_compile_noovf', 1),
]

# ---------------------------------------------------------------- TransferAv from TransferUv
TR = [
    ("""  STATUS-vir row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS US3): D6's L2 value (stage 0b, `UV.unesc_packed_cv_value` over `eUv'`)
  carried onto the TYPED instance that S2B's chain compiles, through S1, as strlcpy's TransferSv: a ⟶₂ `ret` of the typed instance
  is an IR `done` of its `lowerT` (`s1_refines`), which is `eUv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eUv'`
  (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.""",
     """  STATUS-vir row 588 stage 2 (PREDICTIONS-ADLER-STATICS AS3): adler32_z's L2 value (stage 0b, `AV.adler_cv_value` over `eAv'`)
  carried onto the TYPED instance that S2B's chain compiles, through S1, as row 586's TransferUv (tools/mk_s2_av.py): a ⟶₂ `ret` of the
  typed instance is an IR `done` of its `lowerT` (`s1_refines`), which is `eAv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of
  `eAv'` (`s1_converse`). No ⟶₂ lemma is new. Partial correctness only.""", 1),
    ('import Brownfield.S2B.StaticsUv', 'import Brownfield.S2B.StaticsAv', 1),
    ('import Brownfield.GreenUnescD6CvV2', 'import Brownfield.GreenAdlerCvV4', 1),
    ('open Brownfield.SD (Seg joinS vOfP hOfP)\n', '', 1),
    ('/-- US3: the typed instance and `eUv\'` have one IR program. -/', '/-- AS3: the typed instance and `eAv\'` have one IR program. -/', 1),
    ("""theorem uv_lowerT_link (size k fr ua : Int) :
    lowerT (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k)) = lowerT (UV.eUv' ua size fr k) := rfl""",
     """theorem av_lowerT_link (adler len b : Int) :
    lowerT (instL 0 [.const (.cap b)] (eTyA adler len)) = lowerT (AV.eAv' adler b len) := rfl""", 1),
    ("""theorem uv_frag_typed (size k fr ua : Int) :
    Fragment.ok (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k)) = true := rfl""",
     """theorem av_frag_typed (adler len b : Int) :
    Fragment.ok (instL 0 [.const (.cap b)] (eTyA adler len)) = true := rfl""", 1),
    ("theorem uv_frag_eUv' (size k fr ua : Int) : Fragment.ok (UV.eUv' ua size fr k) = true := rfl",
     "theorem av_frag_eAv' (adler len b : Int) : Fragment.ok (AV.eAv' adler b len) = true := rfl", 1),
    ("""/-- US3: every ⟶₂ run of S2B's typed instance that returns, returns D6's value: user_args itself (`pair (bool true) (int 0)`)
  when the joined output of the k arguments fits D (size's size_t reading), else NULL; from unchanged, and user_args holding
  `hOfP`: the joined output when it fits. -/
theorem uv_value_typed (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyU size k), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) σq := by""",
     """/-- AS3: every ⟶₂ run of S2B's typed instance that returns, returns zlib's Adler-32 of the len cells at buf continued from
  adler (AdlerSpec's `adlerVal`, as `bits 64`), with the region unchanged. adler_cv_value's hypotheses: len < 2^64 cells, all in
  the region, and on the len = 1 path adler's high half below BASE. -/
theorem av_value_typed (adler b : Int) (L : Nat) (f : Int → Int) (len : Nat) (hlen : len < 2 ^ 64) (hL : len ≤ L)
    (hb0 : len = 1 → (BitVec.ofInt 64 adler).toNat / 65536 % 65536 < 65521)
    (σ σf : Store) (hP : RegionAt b L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap b)] (eTyA adler len), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (.const (.bits .w64 (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 adler).toNat f b len))) : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ RegionAt b L f σq := by""", 1),
    ('(s1_refines _ (uv_frag_typed size k fr ua) (σ ⊎ σf))', '(s1_refines _ (av_frag_typed adler len b) (σ ⊎ σf))', 1),
    ('rw [uv_lowerT_link] at hI', 'rw [av_lowerT_link] at hI', 1),
    ("s1_converse _ (uv_frag_eUv' size k fr ua) (σ ⊎ σf) hI", "s1_converse _ (av_frag_eAv' adler len b) (σ ⊎ σf) hI", 1),
    ('UV.unesc_packed_cv_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg σ σf hP hd hwf',
     'AV.adler_cv_value adler b L f len hlen hL hb0 σ σf hP hd hwf', 1),
    ("""#print axioms Brownfield.S2BS.uv_lowerT_link
#print axioms Brownfield.S2BS.uv_frag_typed
#print axioms Brownfield.S2BS.uv_frag_eUv'
#print axioms Brownfield.S2BS.uv_value_typed""",
     """#print axioms Brownfield.S2BS.av_lowerT_link
#print axioms Brownfield.S2BS.av_frag_typed
#print axioms Brownfield.S2BS.av_frag_eAv'
#print axioms Brownfield.S2BS.av_value_typed""", 1),
]

# ---------------------------------------------------------------- the pinned red: av_link at a different cap
RED = [("raiseT (lowerT (instL 0 [.const (.cap b)] (eTyA adler len))) = AV.eAv' adler b len := rfl",
        "raiseT (lowerT (instL 0 [.const (.cap (b + 1))] (eTyA adler len))) = AV.eAv' adler b len := rfl", 1)]

RESIDUE = [r'\buv_', r'\bUv', 'eUv', 'eTyU', 'Γu', 'ctlU', r'\bsize\b', r'\bfr\b', r'\bua\b', r'\bUS\d', 'D6', 'unesc', 'zs',
           'hOfP', 'joinS', 'prod tbool', 'pointer', 'envRel_cap2 h', 'cap2']


def main(argv):
    out = {}
    src = lambda f: open(os.path.join(S2B, f), encoding='utf-8').read()
    out['Brownfield/S2B/StaticsAv.lean'] = apply('StaticsAv', src('StaticsUv.lean'), ST)
    out['Brownfield/S2B/EnvAv.lean'] = apply('EnvAv', src('EnvUv.lean'), EN)
    out['Brownfield/S2B/TransferAv.lean'] = apply('TransferAv', src('TransferUv.lean'), TR)
    out['attempts/StaticsAvMutL.lean'] = apply('StaticsAvMutL', out['Brownfield/S2B/StaticsAv.lean'], RED)
    for k, s in out.items():
        allow = {'cap2'} if k.endswith('EnvAv.lean') else set()   # envRel_cap1's docstring names EnvCv's envRel_cap2
        left = [r for r in RESIDUE if r not in allow and re.search(r, s)]
        if left:
            raise SystemExit('mk_s2_av: REFUSED, %s: residue %s' % (k, left))
    dry = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    for k, s in out.items():
        p = os.path.join(dry, os.path.basename(k)) if dry else os.path.join(ROOT, k)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(s)
        print('wrote %s (%d lines, %d B)' % (p if dry else k, s.count('\n'), len(s.encode('utf-8'))))
    print('replacements: StaticsAv %d, EnvAv %d, TransferAv %d, red %d' % (len(ST), len(EN), len(TR), len(RED)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
