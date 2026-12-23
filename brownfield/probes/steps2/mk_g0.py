"""mk_g0.py L K OUT: StepsCheckG.lean step 1 = StepsCheckL with StepsCheckK's let-block and D-STORE parts in place of chkL, renamed to
the G names by a fixed map (word boundaries). Refuses unless every marker is found exactly once."""
import re
import sys
Lp, Kp, out = sys.argv[1:4]
L = open(Lp, encoding='utf-8').read().splitlines(keepends=True)
K = open(Kp, encoding='utf-8').read().splitlines(keepends=True)


def one(lines, pred, what):
    hits = [i for i, l in enumerate(lines) if pred(l)]
    if len(hits) != 1:
        sys.exit(f'REFUSED: {what}: {len(hits)} hits')
    return hits[0]


l_def0 = one(L, lambda l: l.startswith('def chkL (P : ParL)'), 'def chkL')
l_def1 = one(L, lambda l: l.startswith("/-- The dispatcher's words at label k"), 'entryL doc')
l_cost0 = one(L, lambda l: l.startswith('theorem chkL_cost'), 'chkL_cost')
l_cost1 = one(L, lambda l: l.startswith('theorem callOkL_spec'), 'callOkL_spec')
l_snd0 = one(L, lambda l: l.startswith('/-- **chkL_sound.**'), 'chkL_sound doc')
l_snd1 = one(L, lambda l: l.startswith('theorem labelsL_spec'), 'labelsL_spec')
l_hdr1 = one(L, lambda l: l.startswith('import Brownfield.StepsCheck2'), 'L import')
k_def0 = one(K, lambda l: l.startswith('/-- A negative constant'), 'negIdx doc')
k_def1 = one(K, lambda l: l.startswith('/-- The checker accepts every label from k on.'), 'labelsK doc')
k_cost0 = one(K, lambda l: l.startswith('theorem chkLet_cost'), 'chkLet_cost')
k_cost1 = one(K, lambda l: l == 'section\n', 'K section')
k_snd0 = one(K, lambda l: l.startswith('/-- **chkLet_sound.**'), 'chkLet_sound doc')
k_snd1 = one(K, lambda l: l.startswith('theorem labelsK_spec'), 'labelsK_spec')
if L[l_def0 - 1].startswith('/--'):
    l_def0 -= 1
assert l_hdr1 < l_def0 < l_def1 < l_cost0 < l_cost1 < l_snd0 < l_snd1
assert k_def0 < k_def1 < k_cost0 < k_cost1 < k_snd0 < k_snd1
HDR = '''/-
  STATUS-vir row 1010, PRICE-STEPS-DN arm C, STEP 1 (a baseline, built before any rule changes): StepsCheckL.lean and
  StepsCheckK.lean merged into one standalone copy under new names (mk_g0.py: L's text, with K's `negIdx`, `chkLet`, `chkK`
  (let-blocks, FAULT leaves, D-STORE) and their proofs in place of `chkL` and `chkL_sound`; every name by a fixed map, L to G).
  Nothing proved elsewhere is edited. Step 2 replaces x by g (PRICE-STEPS-DN ADDENDUM 1); until then this file says what
  StepsCheckK says.
-/
'''
body = (L[l_hdr1:l_def0] + K[k_def0:k_def1] + L[l_def1:l_cost0] + K[k_cost0:k_cost1] + L[l_cost1:l_snd0]
        + K[k_snd0:k_snd1] + L[l_snd1:])
text = HDR + ''.join(body)
MAP = [('NSL', 'NSG'), ('chkK_sound', 'chkG_sound'), ('chkK_cost', 'chkG_cost'), ('chkK', 'chkG'),
       ('labelsK', 'labelsG'), ('refusedK', 'refusedG'), ('cheap_labelK', 'cheap_labelG'), ('cheap_mainK', 'cheap_mainG'),
       ('chkL_sound', 'chkG_sound'), ('chkL_cost', 'chkG_cost'), ('chkL', 'chkG'), ('labelsL_spec', 'labelsG_spec'),
       ('labelsL', 'labelsG'), ('refusedL', 'refusedG'), ('cheap_labelL', 'cheap_labelG'), ('cheap_mainL', 'cheap_mainG'),
       ('ParL', 'ParG'), ('EntL', 'EntG'), ('LP', 'LPG'), ('AVL', 'AVG'), ('InL', 'InG'), ('avL', 'avG'), ('notL', 'notG'),
       ('arithL', 'arithG'), ('evalAL', 'evalAG'), ('mopL', 'mopG'), ('refineL', 'refineG'), ('fitsL', 'fitsG'),
       ('callOkL', 'callOkG'), ('entryL', 'entryG'), ('holds_avL', 'holds_avG'), ('holds_headL', 'holds_headG'),
       ('notL_sound', 'notG_sound'), ('arithL_sound', 'arithG_sound'), ('evalAL_sound', 'evalAG_sound'),
       ('rng_holdsL', 'rng_holdsG'), ('mopL_sound', 'mopG_sound'), ('low_leL', 'low_leG'), ('refineL_sound', 'refineG_sound'),
       ('fits_insideL', 'fits_insideG'), ('callOkL_spec', 'callOkG_spec'), ('entryL_holds', 'entryG_holds'),
       ('leadL_mono', 'leadG_mono'), ('leadL_sound', 'leadG_sound'), ('mainL_holds', 'mainG_holds'), ('leadL', 'leadG'),
       ('mainL', 'mainG'), ('startL', 'startG')]
for a, b in MAP:
    text = re.sub(r'(?<![A-Za-z0-9_])' + re.escape(a) + r'(?![A-Za-z0-9_])', b, text)
left = sorted(set(re.findall(r'(?<![A-Za-z0-9_])([A-Za-z_]+L|NSL|chkK|LP)(?![A-Za-z0-9_])', text)))
open(out, 'x', encoding='utf-8').write(text)
print('lines', text.count('\n'), '; L-suffixed names left (check each is not StepsCheckL\'s own):', left)
