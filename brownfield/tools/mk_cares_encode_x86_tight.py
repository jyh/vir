#!/usr/bin/env python3
"""mk_cares_encode_x86_tight.py — STATUS-vir row 722 cares_encode stage 4, the TIGHT variant (PREDICTIONS-CARES-ENCODE-X86-TIGHT):
Brownfield/S2B/X86TightEv.lean and the red attempts/X86TightEvMutV.lean, from X86Ev, never retyped.

usage: python3 -I tools/mk_cares_encode_x86_tight.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

Row 709's `cares_versions` gives the 1.11.0 writer a region of length cntK (its own size function's VULNERABLE count), which can
be SHORTER than z + 2 (escapes); its L2 value there is the TIGHT one (room |(enc s).1| ≤ Lq, from cares_rel off the bug). So the
version corollary at x86 needs the tight value at x86: X86Ev with `hroom` → `hOutL`, the value triple → `cares_p1_cv_value_tight`
(for BOTH halves: no-fault and value), and the rewrite by `wv_value_typed_tight`. Counted replacements; X86Ev is not edited. The
file name ends in `Ev` so the stage census files it under cares_enc, stage 4.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')
OUTL = "((enc (bsR name fn z 0)).1.length : Int) ≤ Lq"

HDR = """/-
  STATUS-vir row 722 cares_encode stage 4, the TIGHT variant (PREDICTIONS-CARES-ENCODE-X86-TIGHT WY1–WY3): c-ares 1.11.0's
  VULNERABLE writer's VALUE through the x86 edge in a TIGHT room (|(enc s).1| ≤ Lq), by G at its instance: X86Ev re-aimed by
  tools/mk_cares_encode_x86_tight.py at stage 2's `wv_value_typed_tight`. The version corollary (row 709's `cares_versions` at
  x86) gives this writer a region of its size function's length cntK, which can be shorter than z + 2. X86Ev is not edited:
  - `wv_noFaultPVT`: S3's NoFaultP for the typed instance from the TIGHT value triple's safety half over eEv';
  - `cares_p1_x86_value_tight`: ONE application of G and ONE rewrite by `wv_value_typed_tight`.
-/
"""
REPS = [
    ('/-- S3\'s NoFaultP for the 1.11.0 writer\'s typed instance, from the cap-var VALUE triple\'s safety half',
     '/-- S3\'s NoFaultP for the 1.11.0 writer\'s typed instance, from the cap-var TIGHT VALUE triple\'s safety half', 1),
    ('(hroom : z + 2 ≤ (Lq : Int))', '(hOutL : %s)' % OUTL, 2),
    ('hlab hroom', 'hlab hOutL', 3),
    ('EV.cares_p1_cv_value ', 'EV.cares_p1_cv_value_tight ', 1),
    ('(wv_value_typed ', '(wv_value_typed_tight ', 1),
    ("region, every label is shorter than 2^31, and q0's region has room for z + 2 bytes. From G at the instance and ONE rewrite\n"
     "    by wv_value_typed. -/",
     "region, every label is shorter than 2^31, and q0's region has room for the bytes enc writes (the TIGHT room). From G at the\n"
     "    instance and ONE rewrite by wv_value_typed_tight. -/", 1),
    ('w:wv_noFaultPV', 'wv_noFaultPVT', 2), ('w:cares_p1_x86_value', 'cares_p1_x86_value_tight', 2),
    ('#print axioms Brownfield.S2BX.wv_noFaultPV\n', '#print axioms Brownfield.S2BX.wv_noFaultPVT\n', 1),
    ('#print axioms Brownfield.S2BX.cares_p1_x86_value\n', '#print axioms Brownfield.S2BX.cares_p1_x86_value_tight\n', 1),
    ('#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_p1_x86_value\n',
     '#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_p1_x86_value_tight\n', 1),
]
RESIDUE = ['hroom', r'cares_p1_cv_value(?!_tight)', r'wv_value_typed(?!_tight)', r'wv_noFaultPV(?!T)',
           r'cares_p1_x86_value(?!_tight)', 'z \\+ 2 bytes']
RED_LINE = ("  rw [(wv_value_typed_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL σ σf hP hd hw a w σ' hs hwv).1] at h")


def word(name):
    return r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(name)


def build(derive):
    bad = []
    s = open(os.path.join(S2B, 'X86Ev.lean'), encoding='utf-8').read()
    m = re.match(r'/-\n.*?\n-/\n', s, re.S)
    if not m:
        return None, ['X86Ev: no header block']
    s = HDR + s[m.end():]
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            n = len(re.findall(word(old[2:]), s))
            s = re.sub(word(old[2:]), lambda _m, new=new: new, s)
        else:
            n = s.count(old)
            s = s.replace(old, new)
        if derive:
            print('%-44r measured %d typed %d%s' % (old[:44], n, cnt, '' if n == cnt else '   <-- MISMATCH'))
        elif n != cnt:
            bad.append('%r occurs %d times, not %d' % (old[:50], n, cnt))
    left = [r for r in RESIDUE if re.search(r, s)]
    if left:
        bad.append('X86TightEv: residue %s' % left)
    return s, bad


def main(argv):
    derive = '--derive' in argv
    out, bad = build(derive)
    if derive:
        print('residue/header problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_encode_x86_tight: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    lines = out.split('\n')
    hits = [i for i, l in enumerate(lines) if l == RED_LINE]
    if len(hits) != 1:
        print('mk_cares_encode_x86_tight: REFUSED, the value rewrite occurs on %d lines' % len(hits), file=sys.stderr)
        return 2
    red = list(lines)
    del red[hits[0]]
    e = [i for i, l in enumerate(red) if l == '  exact ⟨mm, h⟩']
    if len(e) != 1:
        print('mk_cares_encode_x86_tight: REFUSED, the final exact occurs on %d lines' % len(e), file=sys.stderr)
        return 2
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    targets = [(os.path.join(d, 'X86TightEv.lean') if d else os.path.join(S2B, 'X86TightEv.lean'), out),
               (os.path.join(d, 'X86TightEvMutV.lean') if d else os.path.join(ROOT, 'attempts', 'X86TightEvMutV.lean'),
                '\n'.join(red))]
    for p, t in targets:
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (p, t.count('\n'), len(t.encode('utf-8'))))
    print('the red: deleted line :%d; the final exact is then at :%d, its h at :%d:%d' % (
        hits[0] + 1, e[0] + 1, e[0] + 1, red[e[0]].index('h⟩')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
