"""STATUS-vir row 750, crc32_z's HARDENED stage 4a (PREDICTIONS-HARDENED-CJ-2): derive S2B/InstCvj and S2B/X86Cvj from InstCv
and X86Cv by tools/mk_crc32_cvj_s123.py's TOKEN-LEVEL renames (its rule definitions, exec'd from that file's text, not retyped;
plus `crc32_x86` → `crc32_x86j`), one provenance line per file, and the hand edits below (each anchor at its stated count):
  - InstCvj: `import Brownfield.S2B.SrcTypedCvj` for `…SrcTyped` (the plain file's name carries no family token); `hbyte` on
    crc32_cvj_compiled, passed to cvj_value_typed;
  - X86Cvj: `hbyte` on cvj_noFaultP (passed to crc32_cvj_value) and crc32_x86j (passed to cvj_noFaultP and crc32_cvj_compiled).
Neither file declares a term-independent name (X86Cv's `envRel_cap2` is EnvCv's, reached through EnvCvj's import). Its own check:
the derived text, every renamed token mapped back, differs from the source only in the lines added or edited (printed).
Template: tools/mk_adler_cvj_s4.py (row 748).
usage: python3 -I tools/mk_crc32_cvj_s4.py BROWNFIELD_DIR OUT_DIR   (OUT_DIR/InstCvj.lean, OUT_DIR/X86Cvj.lean opened 'x')"""
import difflib
import os
import re
import sys

src_dir, out_dir = sys.argv[1], sys.argv[2]
gen_path = os.path.join(src_dir, 'tools', 'mk_crc32_cvj_s123.py')
gen = open(gen_path, encoding='utf-8').read()
ns = {}
_argv, sys.argv = sys.argv, ['mk_crc32_cvj_s123.py', src_dir, out_dir]
exec(compile(gen[:gen.index('\n# ---- stage 3')], gen_path, 'exec'), ns)  # the rules only: nothing is written or run
sys.argv = _argv
TOK, HB, edit = ns['TOK'], ns['HB'], ns['edit']
ns['WHOLE'].append(('crc32_x86', 'crc32_x86j'))  # ren_tok reads WHOLE from ns at each call
ren_tok = ns['ren_tok']


def stale(x):
    return ns['stale'](x) or (not ns['exempt'](x) and bool(re.search(r'crc32_x86(?!j)', x)))


EDITS = {
    'InstCv': [
        ('import Brownfield.S2B.SrcTyped\n', 'import Brownfield.S2B.SrcTypedCvj\n', 1),
        ('theorem crc32_cvj_compiled (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)\n',
         'theorem crc32_cvj_compiled (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)\n    ' + HB + '\n', 1),
        ('(cvj_value_typed crc len b g Lb fb fg hlen hinit', '(cvj_value_typed crc len b g Lb fb fg hbyte hlen hinit', 1)],
    'X86Cv': [
        ('theorem cvj_noFaultP (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int) (hlen',
         'theorem cvj_noFaultP (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)\n    ' + HB + '\n    (hlen', 1),
        ('CVVJ.crc32_cvj_value crc len b g Lb fb fg hlen hinit', 'CVVJ.crc32_cvj_value crc len b g Lb fb fg hbyte hlen hinit', 1),
        ('theorem crc32_x86j (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)\n',
         'theorem crc32_x86j (crc len g b : Int) (Lb : Nat) (fb fg : Int → Int)\n    ' + HB + '\n', 1),
        ('cvj_noFaultP crc len g b Lb fb fg hlen hinit', 'cvj_noFaultP crc len g b Lb fb fg hbyte hlen hinit', 1),
        ('Brownfield.S2BI.crc32_cvj_compiled crc len g b Lb fb fg hcrc', 'Brownfield.S2BI.crc32_cvj_compiled crc len g b Lb fb fg hbyte hcrc', 1),
        ('/-- **crc32_x86j.** Every terminating', '/-- **crc32_x86j.** (Row 750, HARDENED: the plain claim plus `hbyte`, every cell of buf\'s region a byte.)\n'
         '    Every terminating', 1)],
}
NOTE = {'InstCv': '`import …SrcTypedCvj`; `hbyte` on crc32_cvj_compiled, passed to cvj_value_typed',
        'X86Cv': '`hbyte` on cvj_noFaultP and crc32_x86j, passed at every call'}

for stem, out_name in [('InstCv', 'InstCvj'), ('X86Cv', 'X86Cvj')]:
    src = open(os.path.join(src_dir, 'Brownfield/S2B/%s.lean' % stem), encoding='utf-8').read()
    touched = {}

    def sub(m):
        y = ren_tok(m.group(0))
        if y != m.group(0):
            touched[m.group(0)] = y
        return y
    t = TOK.sub(sub, src)
    print('%s.lean: %d tokens renamed: %s' % (out_name, len(touched), sorted(touched)))
    again = sorted({x for x in TOK.findall(t) if ren_tok(x) != x and x not in touched.values()})
    assert not again, (stem, 'would rename again', again)
    left = sorted({x for x in TOK.findall(t) if stale(x)})
    assert not left, (stem, left)
    for old, new, n in EDITS[stem]:
        t = edit(t, old, new, n)
    assert t.startswith('/-\n')
    t = ('/-\n  [row 750 crc32 stage 4a, PREDICTIONS-HARDENED-CJ-2: DERIVED from %s.lean by token renames (tools/mk_crc32_cvj_s4.py) '
         'for the HARDENED (`--cap-var --poison-join`) term; then by hand: %s]\n' % (stem, NOTE[stem])) + t[3:]
    inv = {}
    for a, b in touched.items():
        assert inv.setdefault(b, a) == a, ('rename not injective', b)
    back = TOK.sub(lambda m: inv.get(m.group(0), m.group(0)), t)
    d = [l for l in difflib.unified_diff(src.splitlines(), back.splitlines(), lineterm='', n=0)
         if (l.startswith('+') or l.startswith('-')) and not l.startswith('+++') and not l.startswith('---')]
    print('  self-check: %d changed line(s) after mapping names back' % len(d))
    for l in d:
        print('   ', l[:150])
    open(os.path.join(out_dir, '%s.lean' % out_name), 'x').write(t)
