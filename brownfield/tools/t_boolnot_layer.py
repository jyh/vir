#!/usr/bin/env python3
"""t_boolnot_layer.py (STATUS-vir row 917, PREDICTIONS-T-BOOLNOT-LAYER BL2): what `--bool-not` in LAYER mode moves, and that each
moved run is the ONE rewrite the rule claims.

usage (from brownfield/): python3 -I tools/t_boolnot_layer.py OLD_T.py NEW_T.py
POPULATION: every .ll under brownfield/ outside .lake (`find`, sorted; t_voidnot_census's), × t_unchanged's 64 modes, × four configs
(off · voidret · boolnot · both). OLD and NEW run under the SAME config. A run is
  SAME           OLD and NEW give the same outcome (t_unchanged's: the refusal message, or prog, info, table and Lean text);
  REWRITE-EXACT  both accept; NEW's prog is OLD's with every bool_xor(A, true) (row 511's layer reading of `xor i1 A, true`)
                 replaced by `not A`, at least one replaced; NEW's info is OLD's plus `boolnot` (>= 1, absent in OLD); the tables
                 equal; NEW's Lean text is NEW's lean_file of the rewritten prog;
  OTHER          anything else.
Prints per config the counts, the differing runs' split by layer and non-layer, and each differing file. Exit 1 on any OTHER, on
any differing run in a non-layer mode, or on any differing run under a config without boolnot; 0 otherwise; 2 on a usage error.
LIMITS: syntax, not semantics: that `not A` and bool_xor(A, true) agree is read by T's interpreter (selftest A37 on vn, and
tools/cjson_minify_diff.py on cJSON), never here. The 64 modes are t_unchanged's six flags only.
"""
import importlib.util
import itertools
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CONFIGS = [('off', {}), ('voidret', {'voidret': True}), ('boolnot', {'boolnot': True}),
           ('both', {'voidret': True, 'boolnot': True})]
NOT_TRUE = ('prim', 'not', [('bool', True)])


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def population():
    out = subprocess.run(['find', '.', '-name', '*.ll', '-not', '-path', './.lake/*'], capture_output=True, text=True, check=True)
    return sorted(p[2:] if p.startswith('./') else p for p in out.stdout.split())


def rewrite(t):
    """(t with every bool_xor(A, true) = or[and[A, not true], and[not A, true]] replaced by `not A`, the number replaced)."""
    if isinstance(t, list):
        r = [rewrite(u) for u in t]
        return [u for u, _ in r], sum(k for _, k in r)
    if isinstance(t, tuple):
        if len(t) == 3 and t[:2] == ('prim', 'or') and isinstance(t[2], list) and len(t[2]) == 2:
            lt, rt = t[2]
            if (isinstance(lt, tuple) and isinstance(rt, tuple) and len(lt) == 3 and len(rt) == 3
                    and lt[:2] == ('prim', 'and') and rt[:2] == ('prim', 'and') and len(lt[2]) == 2 and len(rt[2]) == 2
                    and lt[2][1] == NOT_TRUE and rt[2][1] == ('bool', True) and rt[2][0] == ('prim', 'not', [lt[2][0]])):
                a, k = rewrite(lt[2][0])
                return ('prim', 'not', [a]), k + 1
        r = [rewrite(u) for u in t]
        return tuple(u for u, _ in r), sum(k for _, k in r)
    return t, 0


def run(T, src, mode, kw):
    poison, layer, nodefault, movechk, movechk_join, capvar = mode
    try:
        prog, info, table = T.translate(src, poison=poison, layer=layer, nodefault=nodefault, movechk=movechk,
                                        movechk_join=movechk_join, capvar=capvar, **kw)
    except T.Reject as e:
        return ('REJ', str(e))
    try:
        txt = T.lean_file(prog, info, 'tl_x')
    except Exception as e:   # a printer failure is an outcome too (t_unchanged's reading)
        txt = 'LEAN_FILE RAISED %s: %s' % (type(e).__name__, e)
    return ('ACC', prog, info, table, txt)


def key(o):
    return o if o[0] == 'REJ' else ('ACC', repr(o[1]), repr(o[2]), repr(o[3]), o[4])


def classify(new_T, a, b):
    if key(a) == key(b):
        return 'SAME'
    if a[0] != 'ACC' or b[0] != 'ACC':
        return 'OTHER'
    rw, k = rewrite(a[1])
    ib = dict(b[2])
    n = ib.pop('boolnot', 0)
    if k < 1 or n < 1 or 'boolnot' in a[2] or repr(ib) != repr(a[2]) or repr(rw) != repr(b[1]) or repr(a[3]) != repr(b[3]):
        return 'OTHER'
    try:
        txt = new_T.lean_file(rw, b[2], 'tl_x')
    except Exception as e:
        txt = 'LEAN_FILE RAISED %s: %s' % (type(e).__name__, e)
    return 'REWRITE-EXACT' if txt == b[4] else 'OTHER'


def main(argv):
    if len(argv) != 3:
        print(__doc__, file=sys.stderr)
        return 2
    old, new = load(argv[1], 'T_old'), load(argv[2], 'T_new')
    files = population()
    if not files:
        print('t_boolnot_layer: REFUSED, no .ll files from %s (run from brownfield/)' % os.getcwd(), file=sys.stderr)
        return 2
    modes = list(itertools.product((False, True), repeat=6))
    print('population: %d .ll files (find, outside .lake) x %d modes = %d runs per config' % (len(files), len(modes),
                                                                                         len(files) * len(modes)))
    bad = 0
    for name, kw in CONFIGS:
        cnt = {'SAME': 0, 'REWRITE-EXACT': 0, 'OTHER': 0}
        split = {'layer': 0, 'nonlayer': 0}
        per = {}
        for f in files:
            src = open(f, encoding='utf-8').read()
            for mode in modes:
                c = classify(new, run(old, src, mode, kw), run(new, src, mode, kw))
                cnt[c] += 1
                if c != 'SAME':
                    lay = 'layer' if mode[1] else 'nonlayer'
                    split[lay] += 1
                    d = per.setdefault(f, {'REWRITE-EXACT': 0, 'OTHER': 0, 'layer': 0, 'nonlayer': 0})
                    d[c] += 1
                    d[lay] += 1
        print('CONFIG %-8s same %d · REWRITE-EXACT %d · OTHER %d · differing: layer %d, non-layer %d · files differing %d'
              % (name, cnt['SAME'], cnt['REWRITE-EXACT'], cnt['OTHER'], split['layer'], split['nonlayer'], len(per)))
        for f, d in per.items():
            print('    %-55s REWRITE-EXACT %3d  OTHER %3d  (layer %d, non-layer %d)'
                  % (f, d['REWRITE-EXACT'], d['OTHER'], d['layer'], d['nonlayer']))
        bad += cnt['OTHER'] + split['nonlayer'] + (0 if kw.get('boolnot') else len(per))
    print('t_boolnot_layer: %s' % ('FAIL (an OTHER, a non-layer move, or a move without the flag)' if bad else
                                   'PASS (every move is the one rewrite, in layer mode, under --bool-not)'))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
