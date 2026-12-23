#!/usr/bin/env python3
"""mk_srcwj1_b40_probe.py — STATUS-vir row 801 S3b: a MEASUREMENT of bf-802's red, never a fix (the form of mk_srcmv_y9_probe.py).

bf-802 (PREDICTIONS-CARES-WHOLE-X86-S3B): of SrcWj1's 36 declarations ONLY w40R (b40, if.end108, the writer's f25R) failed: the
declaration's heartbeat budget ran out at its jump (85:18, the default `hA`, and 79:0, a whnf), and its three users (w34R, w19R,
w15R) failed by dependence. By the block map, b40 is b33's shape (green in bf-802) plus a four-step prefix: `letE cv60`, the load of
name[p], the poison join `pzj_72_raw`, `ofInt 8`. This writes attempts/SrcWj1B40Probe.lean: SrcWj1.lean's text through the
section's `include` line (header, SRWl, jRWn, le61, the variables), then, each under `#count_heartbeats in` with
`set_option Elab.async false` and `set_option debug.skipKernelTC true` (card count-heartbeats-async: the elaboration alone, which
is what maxHeartbeats bounds; MEASUREMENT ONLY, unsound by design, attempts/ only):
  - r{k}, k = 1..12: w40R's statement; intro, h60, goRW, the stepper's first vnorm, then k rounds of
    `try (any_goals (vstepRSNJ; try vnorm WJ.FatWj_subst))` (vrunRSNJ's own round), then `all_goals sorry`;
  - full40: w40R's text whole (the positive control: over 200000 in bf-802);
  - full33: w33R's text whole (the negative control: green at 200000 in bf-802, so its reading must be under 200000).
Read the `Used N heartbeats` lines in file order (tools/hb_table.py): the round whose increment is largest names the step.
usage: python3 -I tools/mk_srcwj1_b40_probe.py   (the output must not exist; opened 'x')
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'SrcWj1.lean')
OUT = os.path.join(ROOT, 'attempts', 'SrcWj1B40Probe.lean')
ROUNDS = 12


def refuse(msg):
    print('mk_srcwj1_b40_probe: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def decl(text, name):
    """The declaration `name`: from its docstring to the line before the next docstring or `end`."""
    ls = text.split('\n')
    i = [j for j, l in enumerate(ls) if l.startswith('theorem %s ' % name)]
    if len(i) != 1:
        refuse('theorem %s found %d times' % (name, len(i)))
    a = max(j for j in range(i[0]) if ls[j].startswith('/--'))
    b = min(j for j in range(i[0] + 1, len(ls)) if ls[j].startswith('/--') or ls[j] == 'end')
    return '\n'.join(ls[a:b]).rstrip('\n')


def main():
    text = open(SRC, encoding='utf-8').read()
    inc = text.index('\ninclude hf hLn\n') + len('\ninclude hf hLn\n')
    head = text[:inc]
    if not head.startswith('/-') or 'import Brownfield.S2B.SrcWj0\n' not in head:
        refuse('unexpected head')
    head = head.replace('import Brownfield.S2B.SrcWj0\n', 'import Brownfield.S2B.SrcWj0\nimport Mathlib.Util.CountHeartbeats\n', 1)
    w40, w33 = decl(text, 'w40R'), decl(text, 'w33R')
    m = re.search(r'^(theorem w40R .*?:= by\n)  intro σ hσ\n  have h60 : t ≤ 2305843009213693952 := htL\n'
                  r'  refine goRW 40 rfl rfl rfl \?_; vrunRSNJ WJ\.FatWj_subst\n  all_goals exact jRWn \(H41 _ \(by assumption\)\) rfl rfl$',
                  w40, re.S | re.M)
    if not m:
        refuse('w40R is not the expected five-line proof')
    stmt = m.group(1)
    pre = 'set_option Elab.async false\nset_option debug.skipKernelTC true\n\n'
    out = [head.rstrip('\n') + '\n\n' + pre]
    for k in range(1, ROUNDS + 1):
        out.append('#count_heartbeats in\n' + stmt.replace('theorem w40R ', 'theorem r%d ' % k, 1)
                   + '  intro σ hσ\n  have h60 : t ≤ 2305843009213693952 := htL\n'
                   + '  refine goRW 40 rfl rfl rfl ?_; (try vnorm WJ.FatWj_subst)\n'
                   + '  iterate %d (try (any_goals (vstepRSNJ; try vnorm WJ.FatWj_subst)))\n' % k
                   + '  all_goals sorry\n')
    # the controls: each whole text, its docstring dropped (a docstring after `in` is a parse error only in the other order, but the
    # copies need no docstring), renamed
    for nm, d, new in (('w40R', w40, 'full40'), ('w33R', w33, 'full33')):
        body = d[d.index('theorem %s ' % nm):].replace('theorem %s ' % nm, 'theorem %s ' % new, 1)
        out.append('#count_heartbeats in\n' + body + '\n')
    out.append('end\n\nend Brownfield.SRCWJ\n')
    txt = '\n'.join(out)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(txt)
    print('%s: %d lines; %d round cuts, full40, full33' % (os.path.relpath(OUT, ROOT), txt.count('\n'), ROUNDS))
    return 0


if __name__ == '__main__':
    sys.exit(main())
