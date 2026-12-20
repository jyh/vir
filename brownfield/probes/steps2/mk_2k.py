#!/usr/bin/env python3
"""Row 1025 (PRICE-STEPS-ADLER-J, route step 1): write Brownfield/StepsCheck2K.lean from the texts of StepsCheck2.lean and
StepsCheckK.lean, by sections and renames, nothing retyped:
  from StepsCheckK: negIdx (+ sound), chkLet, chkK's letE arm, chkLet_cost, chkK_cost, chkLet_sound, chkK_sound's letE arm,
     with L's names mapped to StepsCheck2's (KMAP; `zi`, `hz` and `ldRef` dropped: StepsCheck2 learns nothing from a load);
  from StepsCheck2: chk2 (its letE arm replaced by chkK's), labels2, refused2, chk2_sound (its letE arm replaced by chkK_sound's),
     labels2_spec, cheap_label2, cheap_main2, with chk2/labels2/refused2/cheap_* renamed to the K2 names (SMAP).
Every section marker and every `rep` replacement must occur the stated number of times, or the script refuses; the name map KMAP
is applied uncounted, guarded by the check that no name of the other checkers is left in the code (the read of row 1025, F6).
Usage (from brownfield/): mk_2k.py Brownfield/StepsCheck2.lean Brownfield/StepsCheckK.lean Brownfield/StepsCheck2K.lean"""
import re, sys

S = open(sys.argv[1], encoding='utf-8').read()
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


# ---------------------------------------------------------------- K's pieces
k_neg = cut(K, '/-- A negative constant: a load at it faults. -/', "/-- A let-block's first part", 'negIdx')
k_let = cut(K, "/-- A let-block's first part", '/-- `chkL`, with let-blocks. -/', 'chkLet')
k_chkK = cut(K, '/-- `chkL`, with let-blocks. -/', '/-- The checker accepts every label from k on. -/', 'chkK')
k_letarm = cut(k_chkK, '  | .letE c₁ c₂ => B.empty ||\n', '  | .load off i c => B.empty ||', 'chkK letE arm')
k_cost = cut(K, 'theorem chkLet_cost', 'section\nvariable {tbl : Table}', 'cost lemmas')
k_lsound = cut(K, '/-- **chkLet_sound.**', '/-- **chkK_sound.**', 'chkLet_sound')
k_ksound = cut(K, '/-- **chkK_sound.**', 'theorem labelsK_spec', 'chkK_sound')
k_sarm = cut(k_ksound, '    | letE c₁ c₂ =>\n      have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl\n', '    | load off i c =>',
             'chkK_sound letE arm')

# KMAP: StepsCheckL's names to StepsCheck2's, in order (each count checked over the K text it is applied to)
KMAP = [
    ('(P : ParL)', '(P : Par2)'), ('{P : ParL}', '{P : Par2}'),
    ('(a rx rd : Nat) (zi : Bool)', '(a rx ry : Nat)'), ('{a rx rd : Nat} {zi : Bool}', '{a rx ry : Nat}'),
    ('List AVL', 'List AV2'), ('AVL.Holds', 'AV2.Holds'), ('{v : AVL}', '{v : AV2}'), ('def negIdx : AVL → Bool', 'def negIdx2 : AV2 → Bool'),
    ('{p : LP}', '{p : W × W}'),
    ('chkLet P a rx rd zi kont', 'chkLet2 P a rx ry kont'), ('chkLet P a rx rd zi (fun', 'chkLet2 P a rx ry (fun'),
    ('chkK P a rx rd zi', 'chkK2 P a rx ry'),
    ('(ldRef P.dload zi (avL ρ (off + 1)) (avL (evalAL ρ i) 0) B)', 'B'),
    ('mopL P.xoff q', 'mopA2 P.w32 B q'),
    ('mopL_sound (evalAL_sound hρ _ he) hd ha', 'mopA2_sound (evalA2_sound hρ _ he) hd ha hB'),
    ('low a rx rd B', 'low a rx ry B'),
    ('a + rx * p.x.toNat + rd * p.d', 'a + rx * p.1.toNat + ry * p.2.toNat'),
    ('(zi = true → p.i = 0) →', ''),
    ('InL.not_empty', 'Box.not_empty'), ('InL B p', 'B.In p'), ('low_leL (a := a) (rx := rx) (rd := rd)', 'low_le (a := a) (rx := rx) (ry := ry)'),
    ('negIdx_sound', 'negIdx2_sound'), ('negIdx (avL', 'negIdx2 (av2'), ('(h : negIdx v = true)', '(h : negIdx2 v = true)'),
    ('[negIdx,', '[negIdx2,'),
    ('holds_headL', 'holds_head2'), ('refineL_sound', 'refine2_sound'), ('refineL', 'refine2'),
    ('evalAL_sound', 'evalA2_sound'), ('evalAL', 'evalA2'), ('avL', 'av2'),
    ('[chkLet,', '[chkLet2,'), ('[chkLet]', '[chkLet2]'), ('[chkK,', '[chkK2,'), ('[chkK]', '[chkK2]'),
    ('chkLet_cost', 'chkLet2_cost'), ('chkK_cost', 'chkK2_cost'), ('chkLet_sound', 'chkLet2_sound'),
    ('def chkLet ', 'def chkLet2 '),
]


def kmap(t):
    for old, new in KMAP:
        t = t.replace(old, new)
    # the ldRef lines of the load and store arms: the box is kept (a bullet's first line: the bullet moves to the next line)
    t = re.sub(r'· have hB\' := ldRef_sound[^\n]*\n *', '· ', t)
    t = re.sub(r'\n *have hB\' := ldRef_sound[^\n]*\n', '\n', t)
    return t


k_neg, k_let, k_letarm, k_cost, k_lsound, k_sarm = map(kmap, (k_neg, k_let, k_letarm, k_cost, k_lsound, k_sarm))
# the zi/hz plumbing in the run lemmas
k_lsound = rep(k_lsound, 'intro hk c ρA ρ B s m W₁ hc hρ hB hz hr', 'intro hk c ρA ρ B s m W₁ hc hρ hB hr', 1, 'lsound intro')
k_lsound = rep(k_lsound, ' hz hr', ' hr', 6, 'lsound hz')            # letE, load, store, mop, ite (2)
k_lsound = rep(k_lsound, ' hB\' hr', ' hB hr', 2, 'lsound hB\'')       # load, store: the box is kept
k_sarm = rep(k_sarm, 'hB\' hz hr\')', 'hB\' hr\')', 1, 'sarm lambda')
k_sarm = rep(k_sarm, 'hc.2 hρ hB hz hr', 'hc.2 hρ hB hr', 1, 'sarm call')
k_sarm = rep(k_sarm, 'hB hz hr\n', 'hB hr\n', 1, 'sarm ih')

# ---------------------------------------------------------------- StepsCheck2's pieces
s_chk2 = cut(S, '/-- Every run of c, with the words ρ, (x, y) in B', "/-- The dispatcher's words at label k", 'chk2')
s_labels = cut(S, '/-- The checker accepts every label from k on. -/', '/-! ## It is right -/', 'labels2')
s_sound = cut(S, '/-- **chk2_sound.**', 'theorem labels2_spec', 'chk2_sound')
s_spec = cut(S, 'theorem labels2_spec', '/-! ## The code before the first call -/', 'labels2_spec')
s_main = cut(S, '/-- **cheap_main2.**', '\nend\n\nend Brownfield.NS2', 'cheap_main2')

s_letarm = cut(s_chk2, '  | .letE c₁ c₂, ρ, B, s => B.empty ||\n', '  | .load off i c, ρ, B, s => B.empty ||', 'chk2 letE arm')
s_sarm = cut(s_sound, '    | letE c₁ c₂ =>\n      cases c₁ <;> simp only [chk2,', '    | load off i c =>', 'chk2_sound letE arm')


def smap(t):
    t = re.sub(r'\bchk2', 'chkK2', t)
    t = re.sub(r'\blabels2', 'labelsK2', t)
    t = re.sub(r'\brefused2', 'refusedK2', t)
    t = re.sub(r'\bcheap_label2', 'cheap_labelK2', t)
    t = re.sub(r'\bcheap_main2', 'cheap_mainK2', t)
    return t


# chkK2 is a def by `match` on c (K's form, which takes the letE arm's continuation): chk2's pattern-matching arms take one more
# argument each, so the arm K gives is rewritten into chk2's argument form
k_letarm2 = rep(k_letarm, '  | .letE c₁ c₂ => B.empty ||\n', '  | .letE c₁ c₂, ρ, B, s => B.empty ||\n', 1, 'letarm head')
k_letarm2 = rep(k_letarm2, 'chkK2 P a rx ry c₂ (', 'chkK2 P a rx ry c₂ (', 2, 'letarm calls')
s_chkK2 = rep(s_chk2, s_letarm, k_letarm2, 1, 'chk2 letE arm swap')
s_soundK2 = rep(s_sound, s_sarm, k_sarm, 1, 'chk2_sound letE arm swap')
s_chkK2, s_labels, s_soundK2, s_spec, s_main = map(smap, (s_chkK2, s_labels, s_soundK2, s_spec, s_main))
s_chkK2 = rep(s_chkK2, '/-- Every run of c, with the words ρ, (x, y) in B', '/-- `chk2`, with let-blocks. Every run of c, with the words ρ, (x, y) in B', 1, 'chkK2 doc')

HEAD = '''/-
  STATUS-vir row 1025 (PRICE-STEPS-ADLER-J), route step 1: StepsCheck2's checker with StepsCheckK's LET-BLOCKS and FAULT leaves.
  WRITTEN BY A SCRIPT (probes/steps2/mk_2k.py) from the texts of StepsCheck2.lean and StepsCheckK.lean: sections and
  renames only. GENERIC: names no program. StepsCheck2.lean is used as it is (its words, box, abstract values, rules and lemmas;
  `lead2`, `start2`, `lead2_sound` for the main code); StepsCheckK.lean is not imported; nothing is edited.
  A let-block is `letE c₁ c₂` whose first part c₁ is more than a return: it branches, loads, and returns, and c₂ runs on the words it
  returns put before the env of the letE (`stepW`: letE pushes (c₂, ρ), a ret with a frame pops it). StepsCheck2 refuses it.
  `chkK2` is `chk2` but for that case: it checks c₁ with `chkLet2`, whose `ret` hands its words to a continuation, here
  `fun ws B s => chkK2 … c₂ (ws ++ ρ) B s`. In a let-block's first part: a call is refused; a load at a NEGATIVE CONSTANT index is a
  FAULT leaf, only its price is checked (`stepW` needs 0 ≤ index, so the run ends there); a nested let-block is refused; anything else
  as `chk2`. StepsCheck2 learns nothing from a load, so a load keeps the box (K's `ldRef` and `zi` have no counterpart here).
  `chkLet2_sound`, `chkK2_sound`, `cheap_labelK2`, `cheap_mainK2`: as StepsCheck2's, the runs now from `.run c ρ [(c₂, ρ₂)]` inside one.
-/
import Brownfield.StepsCheck2

namespace Brownfield.NS2K
open VIRC S3 K7 Brownfield.NS Brownfield.NS2

'''

TAIL = '''
end

end Brownfield.NS2K

#print axioms Brownfield.NS2K.chkK2_sound
#print axioms Brownfield.NS2K.cheap_mainK2
'''

body = (HEAD + k_neg + k_let + s_chkK2 + s_labels + '/-! ## It is right -/\n\n' + k_cost
        + 'section\nvariable {tbl : Table}\n\n' + k_lsound + s_soundK2 + s_spec + '/-! ## The whole program -/\n\n' + s_main + TAIL)
# no name of the other checkers in the CODE (comments are stripped first: the header names them on purpose)
code = re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', body, flags=re.S))
left = [w for w in (r'\bParL\b', r'\bAVL\b', r'\bavL\b', r'\bevalAL', r'\bInL\b', r'\bLP\b', r'\bldRef', r'P\.dload', r'P\.xoff',
                    r'\bzi\b', r'\bhz\b', r'\brd\b', r'\bp\.d\b', r'\bp\.x\b', r'\bchkLet\b', r'\bchkK\b', r'\blabels2\b', r'\bchk2\b',
                    r'\brefused2\b', r'\bcheap_label2\b', r'\bcheap_main2\b', r'\bnegIdx\b', r'\bmopL', r'\brefineL', r'holds_headL',
                    r'low_leL', r'chk2_sound', r'chk2_cost') if re.search(w, code)]
if left:
    sys.exit(f'REFUSED: names of the other checkers left in the code: {left}')
open(dst, 'x', encoding='utf-8').write(body)
print('wrote', dst, len(body.splitlines()), 'lines')
