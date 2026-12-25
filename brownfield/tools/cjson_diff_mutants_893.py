"""cjson_diff_mutants_893.py (STATUS-vir row 893): a non-author reader's harness for tools/cjson_minify_diff.py (its arms
CONTROL, M-flip, M-asan, M-short), run unchanged, with ONE arm added by vir: M-swap (rows 1 and 2 exchanged). The docstring
below is the reader's. usage: python3 -I tools/cjson_diff_mutants_893.py <brownfield dir> <scratch dir>"""
"""evidence (non-author), vir row 888: the comparator's NATIVE side, mutated. Runs vir's cjson_minify_diff.main unchanged,
with modes() cut to two (D16 all-0, and H) and TABLE pointed at a mutated copy. Arms:
  M-flip : one OK row's first cell byte changed  -> must DIFFER on that case in both modes (rc 1)
  M-asan : one READ-at-n row's offset changed to n+2 -> must DIFFER in both (no PROBE admits +2 at i=n)
  M-short: the table's last row dropped            -> what does the comparator say? (it reads the table, not the population)
  CONTROL: the table unmodified                    -> rc 0, agree all
usage: python3 -I vir-r888-mutants.py <brownfield dir> <scratch dir>"""
import importlib.util, io, os, sys, contextlib
bf, scr = sys.argv[1], sys.argv[2]
os.chdir(bf)
spec = importlib.util.spec_from_file_location('cmd', 'tools/cjson_minify_diff.py'); D = importlib.util.module_from_spec(spec); spec.loader.exec_module(D)
full = D.modes
D.modes = lambda: [m for m in full() if m[0].startswith('D16 poison=0 layer=0 nodefault=0 movechk=0') or m[0].startswith('H ')]
rows = open(D.TABLE, encoding='utf-8').read().splitlines(True)
def mk(name, f):
    p = os.path.join(scr, 'native-%s.txt' % name); open(p, 'w', encoding='utf-8').write(''.join(f(list(rows)))); return p
def flip(r):
    for i, l in enumerate(r):
        k, w = l.rstrip('\n').split(' -> ', 1)
        if w.startswith('OK ') and k != '-':
            h = w[3:]; nb = '%02x' % (int(h[:2], 16) ^ 1); r[i] = '%s -> OK %s%s\n' % (k, nb, h[2:]); print('  M-flip row', i, k, w, '->', r[i].strip()); return r
def asan(r):
    import re
    for i, l in enumerate(r):
        k, w = l.rstrip('\n').split(' -> ', 1)
        m = re.match(r'(ASAN:\S+ READ at )(\d+)( of a )(\d+)(-byte region)$', w)
        if m and int(m.group(2)) == int(m.group(4)):
            r[i] = '%s -> %s%d%s%s%s\n' % (k, m.group(1), int(m.group(2)) + 2, m.group(3), m.group(4), m.group(5)); print('  M-asan row', i, r[i].strip()); return r
for name, f in [('CONTROL', lambda r: r), ('M-flip', flip), ('M-asan', asan), ('M-short', lambda r: r[:-1]), ('M-swap', lambda r: r[:1] + [r[2], r[1]] + r[3:])]:
    D.TABLE = mk(name, f)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = D.main(['tools/llvm2s1.py'])
    out = buf.getvalue().splitlines()
    print('%-8s rc=%d | %s' % (name, rc, ' | '.join(l.strip()[:150] for l in out if l.startswith(('table:', 'population:', 'AGREE', 'DIFFER', 'cjson_minify_diff', '    DIFFER')))))
