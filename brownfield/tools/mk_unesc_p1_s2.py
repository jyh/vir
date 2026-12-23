#!/usr/bin/env python3
"""mk_unesc_p1_s2.py — STATUS-vir row 705 stage 2 (PREDICTIONS-SUDO-P1-STATICS): write p1's statics, env and value transfer, and the
pinned red, never by hand.

usage: python3 -I tools/mk_unesc_p1_s2.py [--dry-run]     (any cwd; paths are taken from this file's location)

Brownfield/S2B/StaticsUp, EnvUp and TransferUp are D6's StaticsUv, EnvUv and TransferUv (row 586 stage 2) under COUNTED
replacements: each names its expected count (derived by script over the sources) and the tool refuses (rc 2) on any other count or
on an old name that survives. Each file's header comment is replaced whole. TransferUp keeps TransferUv's PROOF TEXT and takes p1's
STATEMENT (row 704's two extra hypotheses, hnb and hSD, and its fixed post: `vT`, and user_args holding the joined output with its
last byte overwritten by NUL, as m2's TransferMvV states its `put` post) by four literal blocks.
attempts/StaticsUpMutL.lean (PS5) is StaticsUp with up_link's cap list swapped to [cap ua, cap fr]: one line.
Every output must not exist (opened 'x').
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')

NAMES = [("UV.eUv'", "UP.eUp'"), ('Γu', 'Γp'), ('uvTr', 'upTr'), ('eTyU', 'eTyUp'), ('uvBody', 'upBody'),
         ('uvBody_ok2', 'upBody_ok2'), ('uv_ok2', 'up_ok2'), ('ctlU_ok2_big', 'ctlUp_ok2_big'), ('uv_hT_len', 'up_hT_len'),
         ('uv_hT', 'up_hT'), ('uv_good', 'up_good'), ('uv_hlen', 'up_hlen'), ('uv_link', 'up_link'),
         ('uv_typedB', 'up_typedB'), ('uv_wfB', 'up_wfB'), ('uv_fnOk', 'up_fnOk'), ('uv_compile_noovf', 'up_compile_noovf'),
         ('uv_lowerT_link', 'up_lowerT_link'), ('uv_frag_typed', 'up_frag_typed'), ("uv_frag_eUv'", "up_frag_eUp'"),
         ('uv_value_typed', 'up_value_typed'), ('US1', 'PS1'), ('US2', 'PS2'), ('US3', 'PS3'), ('US4', 'PS4')]

HDR = {
    'StaticsUp': """/-
  STATUS-vir row 705 stage 2 (PREDICTIONS-SUDO-P1-STATICS PS1, PS2): the static premises of S2B's `compile_refines_noovf` for
  p1's typed term `eTyUp` (stage 1), and its link to the term the L2 proofs are about (`UP.eUp'`, stage 0b). D6's StaticsUv,
  names changed by tools/mk_unesc_p1_s2.py: two `ofInt .w64` binds (size, k), and Γ₀ = [CAP_from, CAP_user_args].
-/
""",
    'EnvUp': """/-
  STATUS-vir row 705 stage 2 (PREDICTIONS-SUDO-P1-STATICS PS4): three of S2B `compile_refines_noovf`'s four semantic premises for
  p1's typed instance, as D6's EnvUv (names changed by tools/mk_unesc_p1_s2.py). `EnvRel` is two `VRel.cap`s by the generic
  `envRel_cap2` (from's cap first, Γ₀'s order); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays
  a hypothesis here (stage 3).
-/
""",
    'TransferUp': """/-
  STATUS-vir row 705 stage 2 (PREDICTIONS-SUDO-P1-STATICS PS3): p1's L2 value off the bug (stage 0b, `UP.unesc_packed_p1_cv_value`
  over `eUp'`) carried onto the TYPED instance that S2B's chain compiles, through S1, as D6's TransferUv (its proof text; the
  statement is p1's, by tools/mk_unesc_p1_s2.py): a ⟶₂ `ret` of the typed instance is an IR `done` of its `lowerT`
  (`s1_refines`), which is `eUp'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eUp'` (`s1_converse`). No ⟶₂ lemma is new.
  Partial correctness only.
-/
""",
}

T_DOC_OLD = """/-- US3: every ⟶₂ run of S2B's typed instance that returns, returns D6's value: user_args itself (`pair (bool true) (int 0)`)
  when the joined output of the k arguments fits D (size's size_t reading), else NULL; from unchanged, and user_args holding
  `hOfP`: the joined output when it fits. -/"""
T_DOC_NEW = """/-- PS3: every ⟶₂ run of S2B's typed instance that returns, returns p1's value on the domain (no argument hits the bug, and the
  joined output fits D, size's size_t reading): user_args itself (`pair (bool true) (int 0)`); from unchanged, and user_args
  holding the joined output with its last byte overwritten by NUL. -/"""
T_HYP_OLD = """    (hseg : Seg fr Lf ff 0 zs)
    (σ σf : Store)"""
T_HYP_NEW = """    (hseg : Seg fr Lf ff 0 zs) (hnb : NoBug fr ff 0 zs)
    (hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat)
    (σ σf : Store)"""
T_POST_OLD = """    valOf w = valOf (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) σq := by"""
T_POST_NEW = """    valOf w = valOf vT ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) σq := by"""
T_CALL_OLD = 'UV.unesc_packed_cv_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg σ σf hP hd hwf'
T_CALL_NEW = 'UP.unesc_packed_p1_cv_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg hnb hSD σ σf hP hd hwf'
T_OPEN_OLD = 'open Brownfield.SD (Seg joinS vOfP hOfP)\n'
T_OPEN_NEW = 'open Brownfield.SD (Seg joinS)\nopen Brownfield.SU (put vT)\nopen Brownfield.SP1 (NoBug)\n'

# (source, output, literal blocks (old, new, count), expected name counts AFTER the literals; names absent here must count 0)
FILES = [
    ('StaticsUv', 'StaticsUp',
     [('import Brownfield.S2B.TypedUv\n', 'import Brownfield.S2B.TypedUp\n', 1),
      ('import Brownfield.GreenUnescD6Cv\n', 'import Brownfield.GreenUnescD6P1CvV\n', 1)],
     {"UV.eUv'": 1, 'Γu': 4, 'eTyU': 7, 'uvBody': 3, 'uvBody_ok2': 2, 'uv_ok2': 2, 'ctlU_ok2_big': 2, 'uv_hT_len': 2,
      'uv_hT': 2, 'uv_good': 2, 'uv_hlen': 2, 'uv_link': 2, 'US1': 1, 'US2': 3}),
    ('EnvUv', 'EnvUp',
     [('import Brownfield.S2B.StaticsUv\n', 'import Brownfield.S2B.StaticsUp\n', 1),
      ("D6's S2B instance", "p1's S2B instance", 1)],
     {'Γu': 4, 'uvTr': 2, 'eTyU': 6, 'uv_ok2': 1, 'uv_hT': 1, 'uv_good': 1, 'uv_hlen': 1, 'uv_typedB': 1, 'uv_wfB': 1,
      'uv_fnOk': 1, 'uv_compile_noovf': 3}),
    ('TransferUv', 'TransferUp',
     [('import Brownfield.S2B.StaticsUv\n', 'import Brownfield.S2B.StaticsUp\n', 1),
      ('import Brownfield.GreenUnescD6CvV2\n', 'import Brownfield.GreenUnescD6P1CvV\n', 1),
      (T_OPEN_OLD, T_OPEN_NEW, 1), (T_DOC_OLD, T_DOC_NEW, 1), (T_HYP_OLD, T_HYP_NEW, 1), (T_POST_OLD, T_POST_NEW, 1),
      (T_CALL_OLD, T_CALL_NEW, 1)],
     {"UV.eUv'": 2, 'eTyU': 3, 'uv_lowerT_link': 3, 'uv_frag_typed': 3, "uv_frag_eUv'": 3, 'uv_value_typed': 2, 'US3': 1}),
]

LINK_OLD = "[.const (.cap fr), .const (.cap ua)]"
LINK_NEW = "[.const (.cap ua), .const (.cap fr)]"


def word(name):
    return r"(?<![A-Za-z0-9_'₀-₉])%s(?![A-Za-z0-9_'!?₀-₉])" % re.escape(name)


def gen(src_name, out_name, literals, counts, bad):
    s = open(os.path.join(S2B, src_name + '.lean'), encoding='utf-8').read()
    end = s.index('-/\n') + 3
    if not s.startswith('/-\n  STATUS-vir row 586 stage 2'):
        bad.append('%s: unexpected header' % src_name)
    s = HDR[out_name] + s[end:]
    for old, new, n in literals:
        c = s.count(old)
        if c != n:
            bad.append('%s literal %r: %d (expected %d)' % (src_name, old[:40], c, n))
        s = s.replace(old, new)
    for old, new in NAMES:
        s, c = re.subn(word(old), new, s)
        if c != counts.get(old, 0):
            bad.append('%s %s: %d (expected %d)' % (src_name, old, c, counts.get(old, 0)))
    for old, _ in NAMES:
        if re.search(word(old), s):
            bad.append('%s: %s survives' % (out_name, old))
    body = s[len(HDR[out_name]):]   # the new header names D6's file as the template on purpose
    # 'D6' as a word: p1's own module name GreenUnescD6P1CvV contains it
    for old, pat in (('D6', r'(?<![A-Za-z0-9])D6(?![A-Za-z0-9])'), ('vOfP', 'vOfP'), ('hOfP', 'hOfP'), ('UV.', r'UV\.'),
                     ('unesc_packed_cv_value', r'(?<!p1_)unesc_packed_cv_value')):
        if re.search(pat, body):
            bad.append('%s: %r survives below the header' % (out_name, old))
    return s


def main(argv):
    bad, outs = [], {}
    for src_name, out_name, literals, counts in FILES:
        outs[out_name] = gen(src_name, out_name, literals, counts, bad)
    st = outs['StaticsUp'].split('\n')
    hits = [i for i, l in enumerate(st) if "= UP.eUp' ua size fr k := rfl" in l]
    if len(hits) != 1 or st[hits[0]].count(LINK_OLD) != 1:
        bad.append('up_link line: %d hits' % len(hits))
    if bad:
        print('mk_unesc_p1_s2: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    mut = list(st)
    mut[hits[0]] = mut[hits[0]].replace(LINK_OLD, LINK_NEW)
    outs['MUT'] = '\n'.join(mut)
    doc = next(i for i in range(hits[0], 0, -1) if st[i].startswith('/--'))
    print('up_link: changed line :%d (rfl at :%d:%d); its docstring opens at :%d; set_option at :%d' % (
        hits[0] + 1, hits[0] + 1, st[hits[0]].rfind('rfl'), doc + 1, doc))
    for k, v in outs.items():
        print('%-10s %3d lines %6d B' % (k, v.count('\n'), len(v.encode('utf-8'))))
    if '--dry-run' in argv:
        print('DRY RUN: nothing written')
        return 0
    paths = {'StaticsUp': os.path.join(S2B, 'StaticsUp.lean'), 'EnvUp': os.path.join(S2B, 'EnvUp.lean'),
             'TransferUp': os.path.join(S2B, 'TransferUp.lean'), 'MUT': os.path.join(ROOT, 'attempts', 'StaticsUpMutL.lean')}
    for k, p in paths.items():
        with open(p, 'x', encoding='utf-8') as f:
            f.write(outs[k])
        print('wrote %s' % os.path.relpath(p, ROOT))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
