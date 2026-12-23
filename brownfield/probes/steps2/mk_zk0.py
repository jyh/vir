#!/usr/bin/env python3
"""Row 1024 (PRICE-STEPS-Z-K, route step 1, a BASELINE): write Brownfield/StepsCheckZK.lean, StepsCheckZ.lean with let-blocks and
FAULT leaves (the page's item 1), a standalone copy in its own namespace, by sections and counted replacements, nothing retyped
but the header, chkLetZ_sound's statement and its first five lines (StepsCheck2K's chkLet2_sound's, with Z's hypotheses):
  from StepsCheckZ.lean: everything, in namespace Brownfield.NSZK; and from its OWN chkZ, chkZ_cost and chkZ_sound arms the new
     chkLetZ, chkLetZ_cost and chkLetZ_sound (a return hands its words, box and price to a continuation `kont`; a load at a
     negative constant is a FAULT leaf: only its price is checked; a call is refused; every other arm is chkZ's, so Z-LOAD,
     Z-STORE, Z-TEST and Z-KNOWN hold inside a let-block as outside);
  from StepsCheck2K.lean (row 1025): negIdx2 and its lemma (as negIdxZ), chkLet2_sound's return arm, chkK2_cost's and chkK2_sound's
     letE arms (as chkZ's: a first part that is more than a return is checked by chkLetZ, its continuation chkZ of the rest).
Every marker and every replacement must occur the stated number of times, or the script refuses; after the replacements no
`chkLet2`, `chkK2`, `AV2`, `evalA2` or `negIdx2` may be left. Refuses an existing output.
Usage (from brownfield/): python3 -I -B probes/steps2/mk_zk0.py Brownfield/StepsCheckZ.lean Brownfield/StepsCheck2K.lean \
  Brownfield/StepsCheckZK.lean"""
import re, sys

Z = open(sys.argv[1], encoding='utf-8').read()
K = open(sys.argv[2], encoding='utf-8').read()
dst = sys.argv[3]


def cut(t, a, b, name):
    if t.count(a) != 1:
        sys.exit(f'REFUSED {name}: start marker occurs {t.count(a)} times: {a[:60]!r}')
    i = t.index(a)
    j = t.find(b, i + len(a))
    if j < 0:
        sys.exit(f'REFUSED {name}: no end marker after the start: {b[:60]!r}')
    return t[i:j]


def rep(t, old, new, n, name):
    c = t.count(old)
    if c != n:
        sys.exit(f'REFUSED {name}: {old[:70]!r} occurs {c} times, expected {n}')
    return t.replace(old, new)


# ---------------------------------------------------------------- StepsCheckZ's sections
M_IMP = 'import Brownfield.StepsCheck2\n'
M_CHK = '/-- Every run of c, with the words ρ, (x, Z) in B, ZP where x ≤ zx and the price s so far, stays within a + rx * x + rz * Z. -/'
M_ENT = "/-- The dispatcher's words at label k:"
M_COST = 'theorem chkZ_cost {P : ParZ}'
M_CALL = 'theorem callOkZ_spec {P : ParZ}'
M_SND = '/-- **chkZ_sound.**'
M_LAB = 'theorem labelsZ_spec {P : ParZ}'
for m in (M_IMP, M_CHK, M_ENT, M_COST, M_CALL, M_SND, M_LAB):
    if Z.count(m) != 1:
        sys.exit(f'REFUSED: marker {m[:50]!r} occurs {Z.count(m)} times')
iI, iC, iE, iK, iL, iS, iB = (Z.index(m) for m in (M_IMP, M_CHK, M_ENT, M_COST, M_CALL, M_SND, M_LAB))
assert iI < iC < iE < iK < iL < iS < iB
PRE, CHKZ, MID1, COST, MID2, SOUND, POST = Z[iI:iC], Z[iC:iE], Z[iE:iK], Z[iK:iL], Z[iL:iS], Z[iS:iB], Z[iB:]

# ---------------------------------------------------------------- StepsCheck2K's pieces
k_neg = cut(K, '/-- A negative constant: a load at it faults. -/', "/-- A let-block's first part", 'negIdx2')
k_lsound = cut(K, '/-- **chkLet2_sound.**', '/-- **chkK2_sound.**', 'chkLet2_sound')
k_ret = cut(k_lsound, '    | ret o =>\n', '    | letE c₁ c₃ =>\n', 'chkLet2_sound ret arm')
k_ksound = cut(K, '/-- **chkK2_sound.**', 'theorem labelsK2_spec', 'chkK2_sound')
k_sarm = cut(k_ksound, '    | letE c₁ c₂ =>\n      have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl\n', '    | load off i c =>',
             'chkK2_sound letE arm')
k_cost = cut(K, 'theorem chkK2_cost', 'section\nvariable {tbl : Table}', 'chkK2_cost')
k_carm = cut(k_cost, '  | letE c₁ c₂ =>\n', '  | _ =>', 'chkK2_cost letE arm')

# negIdxZ
neg = rep(k_neg, 'negIdx2', 'negIdxZ', 4, 'negIdxZ names')
neg = rep(neg, 'AV2', 'AVZ', 3, 'negIdxZ types')
neg = rep(neg, '{p : W × W}', '{p : LP}', 1, 'negIdxZ p')

# chkLetZ, from chkZ's own text
let_ = rep(CHKZ, M_CHK, "/-- A let-block's first part, as `chkZ`: its `ret` hands (the words, the box, the price) to `kont`; a load at a "
           "negative constant is a FAULT leaf\n    (only its price is checked: the run ends there); a call is refused. -/", 1, 'chkLetZ doc')
let_ = rep(let_, 'def chkZ (P : ParZ) (a rx rz : Nat) (zi : Bool) (zx : Int) : WCode → List AVZ → Box → Nat → Bool',
           'def chkLetZ (P : ParZ) (a rx rz : Nat) (zi : Bool) (zx : Int) (kont : List AVZ → Box → Nat → Bool) :\n'
           '    WCode → List AVZ → Box → Nat → Bool', 1, 'chkLetZ head')
let_ = rep(let_, '  | .ret o, _, B, s => B.empty || decide (s + cost P.nt (.ret o) ≤ low a rx rz B)',
           '  | .ret o, ρ, B, s => B.empty ||\n'
           '    (decide (s + cost P.nt (.ret o) ≤ low a rx rz B) && kont (evalAZ ρ o) B (s + cost P.nt (.ret o)))', 1, 'chkLetZ ret')
let_ = rep(let_, 'chkZ P a rx rz zi zx ', 'chkLetZ P a rx rz zi zx kont ', 6, 'chkLetZ recursion')
let_ = rep(let_, '(decide (s + cost P.nt (.load off i c) ≤ low a rx rz B) &&\n'
                 '      chkLetZ P a rx rz zi zx kont c (ldZ zi zx (avZ ρ off) (avZ ρ (off + 1)) (avZ (evalAZ ρ i) 0) B :: ρ) B\n'
                 '        (s + cost P.nt (.load off i c)))',
           '(decide (s + cost P.nt (.load off i c) ≤ low a rx rz B) &&\n'
           '      (negIdxZ (avZ (evalAZ ρ i) 0) ||\n'
           '        chkLetZ P a rx rz zi zx kont c (ldZ zi zx (avZ ρ off) (avZ ρ (off + 1)) (avZ (evalAZ ρ i) 0) B :: ρ) B\n'
           '          (s + cost P.nt (.load off i c))))', 1, 'chkLetZ load')
app = cut(let_, '  | .app f x, ρ, B, s => B.empty ||\n', '  | .ite o c₁ c₂, ρ, B, s =>', 'chkLetZ app arm')
let_ = rep(let_, app, '  | .app _ _, _, B, _ => B.empty\n', 1, 'chkLetZ app')

# chkZ: its letE arm takes a let-block
chk = rep(CHKZ, '    | _ => false\n  | .load off i c, ρ, B, s => B.empty ||',
          "    | _ => decide (s + 7 ≤ low a rx rz B) &&\n"
          "        chkLetZ P a rx rz zi zx (fun ws B' s' => chkZ P a rx rz zi zx c₂ (ws ++ ρ) B' s') c₁ ρ B (s + 7)\n"
          '  | .load off i c, ρ, B, s => B.empty ||', 1, 'chkZ letE arm')

# chkLetZ_cost, from chkZ_cost
lcost = rep(COST, 'theorem chkZ_cost {P : ParZ} {a rx rz : Nat} {zi : Bool} {zx : Int} {c : WCode}',
            'theorem chkLetZ_cost {P : ParZ} {a rx rz : Nat} {zi : Bool} {zx : Int} {kont : List AVZ → Box → Nat → Bool}\n'
            '    {c : WCode}', 1, 'chkLetZ_cost head')
lcost = rep(lcost, '(h : chkZ P a rx rz zi zx c ρA B s = true)', '(h : chkLetZ P a rx rz zi zx kont c ρA B s = true)', 1, 'chkLetZ_cost h')
lcost = rep(lcost, '  | case _ _ _ _ _ => simp [chkZ] at h\n',
            '  | case _ _ _ _ _ => simp [chkLetZ] at h\n  | app _ _ => simp [chkLetZ, hn] at h\n', 1, 'chkLetZ_cost case/app')
lcost = rep(lcost, 'simp only [chkZ, hn,', 'simp only [chkLetZ, hn,', 2, 'chkLetZ_cost simp')
# chkZ_cost: K2's letE arm
zarm = cut(COST, '  | letE c₁ c₂ =>\n', '  | _ =>', 'chkZ_cost letE arm')
carm = rep(k_carm, 'chkK2', 'chkZ', 1, 'chkZ_cost letE arm names')
cost = rep(COST, zarm, carm, 1, 'chkZ_cost letE arm')

# chkLetZ_sound, from chkZ_sound's arms
if SOUND.count('\n  cases hr with\n') != 1:
    sys.exit('REFUSED: chkZ_sound has not exactly one top-level `cases hr with`')
ARMS = SOUND[SOUND.index('\n  cases hr with\n') + 1:]
zret = cut(ARMS, '    | ret o =>\n', '    | letE c₁ c₂ =>\n', 'chkZ_sound ret arm')
kret = rep(k_ret, 'chkLet2', 'chkLetZ', 1, 'ret arm names')
kret = rep(kret, 'evalA2_sound hρ o he) hB hr', 'evalAZ_sound hρ o he) hB hZ hr', 1, 'ret arm hk')
arms = rep(ARMS, zret, kret, 1, 'chkLetZ_sound ret arm')
zlet = cut(arms, '    | letE c₁ c₂ =>\n', '    | load off i c =>\n', 'chkZ_sound letE arm')
arms = rep(arms, zlet, rep(zlet, 'c₂', 'c₃', 2, 'letE arm c₂'), 1, 'chkLetZ_sound letE arm')
arms = rep(arms, '    | ite o c₁ c₂ =>\n', '    | ite o c₁ c₃ =>\n', 1, 'ite arm c₂')
zapp = arms[arms.index('    | app f y =>\n'):]
if arms.count('    | app f y =>\n') != 1:
    sys.exit('REFUSED: app arm marker')
arms = arms[:arms.index('    | app f y =>\n')] + '    | app f y => simp [chkLetZ, hn] at hc\n\n'
HK = '(fun n\' hn\' => hk n\' (by omega)) '
arms = rep(arms, 'ih n (by omega) hc.2 (List.rel_append (evalAZ_sound hρ o he) hρ) hB hz hZ hr',
           'ih n (by omega) ' + HK + 'hc.2 (List.rel_append (evalAZ_sound hρ o he) hρ) hB hZ hr', 1, 'ih letE')
arms = rep(arms, 'ih n (by omega) hc.2 (.cons hv hρ) hB hz hZ hr', 'ih n (by omega) ' + HK + 'hc2 (.cons hv hρ) hB hZ hr', 1, 'ih load')
arms = rep(arms, 'ih n (by omega) hc2 (.cons trivial (.cons trivial hρ)) hB hz\n',
           'ih n (by omega) ' + HK + 'hc2 (.cons trivial (.cons trivial hρ)) hB\n', 1, 'ih store')
arms = rep(arms, 'ih n (by omega) hc.2 (.cons (mopZ_sound (evalAZ_sound hρ _ he) hd ha) hρ) hB hz hZ hr',
           'ih n (by omega) ' + HK + 'hc.2 (.cons (mopZ_sound (evalAZ_sound hρ _ he) hd ha) hρ) hB hZ hr', 1, 'ih mop')
for t in ('true', 'false'):
    h = 'hc.1.2' if t == 'true' else 'hc.2'
    arms = rep(arms, f'ih n (by omega) {h} hρ (zkB_sound (refineZ_sound (t := {t}) hw hB) hZ) hz hZ hr',
               f'ih n (by omega) {HK}{h} hρ (zkB_sound (refineZ_sound (t := {t}) hw hB) hZ) hZ hr', 1, f'ih ite {t}')
arms = rep(arms, '      simp only [chkZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc\n'
                 '      simp only [stepW] at hs\n      split at hs\n      · rename_i base len iw hb hl he\n',
           '      simp only [chkLetZ, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc\n'
           '      simp only [stepW] at hs\n      split at hs\n      · rename_i base len iw hb hl he\n', 1, 'load arm simp')
arms = rep(arms, '          simp only [Option.some.injEq] at hs; subst hs\n          have hv := ldZ_sound',
           '          simp only [Option.some.injEq] at hs; subst hs\n'
           '          rcases hc.2 with hneg | hc2\n'
           "          · have hneg' := negIdxZ_sound hneg (holds_headZ (evalAZ_sound hρ i he))\n"
           '            exact absurd hin.1 (by omega)\n'
           '          have hv := ldZ_sound', 1, 'load arm FAULT leaf')
arms = rep(arms, 'simp only [chkZ, hn,', 'simp only [chkLetZ, hn,', 4, 'arms simp')
arms = rep(arms, 'simp [chkZ] at hc', 'simp [chkLetZ] at hc', 1, 'case arm')
LSOUND = '''/-- **chkLetZ_sound.** Inside a let-block whose continuation is right for runs of fewer than N steps (from any memory where ZP
    holds as the claim asks), an accepted first part's runs of N steps cost what the claim allows. -/
theorem chkLetZ_sound {P : ParZ} (hnt : tbl.length = P.nt) {a rx rz : Nat} {zi : Bool} {zx : Int}
    {kont : List AVZ → Box → Nat → Bool} {c₂ : WCode} {ρo : List W} {p : LP} (hz : zi = true → p.i = 0) :
    ∀ (N : Nat), (∀ n, n < N → ∀ (wsA : List AVZ) (ws : List W) (B : Box) (s : Nat) (m : WMem) (W₁ : WSt × WMem),
        kont wsA B s = true → List.Forall₂ (AVZ.Holds p) wsA ws → InZ B p → ((p.x.toNat : Int) ≤ zx → ZP m p) →
        WN tbl n (.run c₂ (ws ++ ρo) [], m) W₁ →
        ∃ t, s + t ≤ a + rx * p.x.toNat + rz * p.Z ∧ WC tbl t (.run c₂ (ws ++ ρo) [], m) W₁) →
      ∀ {c : WCode} {ρA : List AVZ} {ρ : List W} {B : Box} {s : Nat} {m : WMem} {W₁ : WSt × WMem},
      chkLetZ P a rx rz zi zx kont c ρA B s = true → List.Forall₂ (AVZ.Holds p) ρA ρ → InZ B p →
      ((p.x.toNat : Int) ≤ zx → ZP m p) → WN tbl N (.run c ρ [(c₂, ρo)], m) W₁ →
      ∃ t, s + t ≤ a + rx * p.x.toNat + rz * p.Z ∧ WC tbl t (.run c ρ [(c₂, ρo)], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hk c ρA ρ B s m W₁ hc hρ hB hZ hr
  have hcost := chkLetZ_cost hc hB
  have hn := InZ.not_empty hB
  have hlow := low_leZ (a := a) (rx := rx) (rz := rz) hB
''' + arms

# chkZ_sound: K2's letE arm
zsarm = cut(SOUND, '    | letE c₁ c₂ =>\n', '    | load off i c =>\n', 'chkZ_sound letE arm (2)')
sarm = rep(k_sarm, 'simp only [chkK2, hn, Bool.false_or] at hc', 'simp only [chkZ, hn, Bool.false_or] at hc', 1, 'K2 letE simp')
sarm = rep(sarm, 'have := ih n (by omega) hc.2 (List.rel_append (evalA2_sound hρ o he) hρ) hB hr',
           'have := ih n (by omega) hc.2 (List.rel_append (evalAZ_sound hρ o he) hρ) hB hz hZ hr', 1, 'K2 letE ih')
sarm = rep(sarm, "exact chkLet2_sound (c₂ := c₂) (ρo := ρ) hnt n\n"
                 "          (fun n' hn' wsA ws B' s' m' W' hkt hws hB' hr' => ih n' (by omega) hkt (List.rel_append hws hρ) hB' hr')\n"
                 '          hc.2 hρ hB hr',
           "exact chkLetZ_sound (c₂ := c₂) (ρo := ρ) hnt hz n\n"
           "          (fun n' hn' wsA ws B' s' m' W' hkt hws hB' hZ' hr' =>\n"
           "            ih n' (by omega) hkt (List.rel_append hws hρ) hB' hz hZ' hr')\n"
           '          hc.2 hρ hB hZ hr', 1, 'K2 letE call')
sound = rep(SOUND, zsarm, sarm, 1, 'chkZ_sound letE arm')

# ---------------------------------------------------------------- the file
HDR = '''/-
  STATUS-vir row 1024 (PRICE-STEPS-Z-K, route step 1, a BASELINE: no Z rule changes): StepsCheckZ.lean with let-blocks and FAULT
  leaves (the page's item 1), a standalone copy in its own namespace, Brownfield.NSZK. WRITTEN BY A SCRIPT (probes/steps2/mk_zk0.py)
  from the texts of StepsCheckZ.lean and StepsCheck2K.lean: every name of StepsCheckZ kept, in the new namespace; added `negIdxZ`,
  `chkLetZ` (chkZ's own arms, but a return hands its words, box and price to a continuation, a load at a negative constant is a
  FAULT leaf, a call is refused), `chkLetZ_cost`, `chkLetZ_sound`; chkZ's letE arm (a first part that is more than a return is
  checked by chkLetZ, its continuation chkZ of the rest) and that arm of chkZ_cost and chkZ_sound. Items 2 and 3 of the page change
  this copy next, each red first. StepsCheckZ.lean is not edited.
-/
'''
pre = rep(PRE, 'namespace Brownfield.NSZ\n', 'namespace Brownfield.NSZK\n', 1, 'namespace')
post = rep(POST, 'end Brownfield.NSZ\n', 'end Brownfield.NSZK\n', 1, 'end namespace')
post = rep(post, '#print axioms Brownfield.NSZ.', '#print axioms Brownfield.NSZK.', 3, 'axioms lines')
post = post.rstrip('\n') + '\n#print axioms Brownfield.NSZK.chkLetZ_sound\n'
text = HDR + pre + neg + let_ + '\n' + chk + MID1 + lcost + cost + MID2 + LSOUND + sound + post
left = sorted(set(re.findall(r'(?<![A-Za-z0-9_])(chkLet2|chkK2|AV2|evalA2|negIdx2|Brownfield\.NSZ(?!K))(?![A-Za-z0-9_])', text)))
if left:
    sys.exit(f'REFUSED: names of the other checkers left: {left}')
open(dst, 'x', encoding='utf-8').write(text)
print(f'wrote {dst}: {text.count(chr(10))} lines (StepsCheckZ.lean {Z.count(chr(10))})')
