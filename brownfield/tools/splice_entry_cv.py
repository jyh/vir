#!/usr/bin/env python3
"""splice_entry_cv.py FILE NAME FAT ARG=name ... -- CAP=value ... : the substitution-aware copy of splice_entry.py (row 565, CC1).

For T's `--cap-var` term, whose entry is OPEN over Γ₀ (the header names Γ₀'s order, index 0 first). The closed instance is
`((raiseT (NAME a ..)).subst 0 v₀).subst 0 v₁ …`: Γ₀ index 0 is replaced first, and each later index drops to 0 in turn, so Γ₀[i] ↦ vᵢ.
This tool runs splice_entry.py UNCHANGED (as a subprocess, its stdout taken whole), then performs that substitution on the text:
a `.var n` under d binders with n ≥ d is Γ₀[n − d]. `CAP=value` maps a Γ₀ name `CAP_<CAP>` to the Int expression `value`, giving
`(.const (.cap value))`. Γ₀'s order is READ from FILE's CAP-VAR header line, never typed here.
Refuses (rc 2): a binder form other than letOp in the entry text (its depth rule is the only one implemented); a bracket that is not
a letOp's argument list; a Γ₀ index with no mapping; a mapping for a name not in Γ₀; any `.var` left at or above its depth."""
import os
import re
import subprocess
import sys


def refuse(msg):
    print('splice_entry_cv: REFUSED, ' + msg, file=sys.stderr)
    return 2


def main(argv):
    if '--' not in argv:
        return refuse('usage: FILE NAME FAT ARG=name ... -- CAP=value ...')
    cut = argv.index('--')
    base, caps = argv[1:cut], argv[cut + 1:]
    if len(base) < 3:
        return refuse('usage: FILE NAME FAT ARG=name ... -- CAP=value ...')
    f = base[0]
    hdr = re.search(r'Γ₀ = \[([^\]]*)\] \(index 0 first\)', open(f, encoding='utf-8').read())
    if not hdr:
        return refuse('no CAP-VAR header naming Γ₀ in %s' % f)
    gamma = [g.strip() for g in hdr.group(1).split(',')]
    cmap = dict(c.split('=', 1) for c in caps)
    for k in cmap:
        if 'CAP_' + k not in gamma:
            return refuse('CAP_%s is not in Γ₀ %s' % (k, gamma))
    vals = []
    for g in gamma:
        if not g.startswith('CAP_') or g[4:] not in cmap:
            return refuse('Γ₀ entry %s has no mapping' % g)
        vals.append('(.const (.cap %s))' % cmap[g[4:]])
    tool = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'splice_entry.py')
    p = subprocess.run([sys.executable, '-I', tool] + base, capture_output=True, text=True)
    if p.returncode != 0:
        sys.stderr.write(p.stderr)
        return refuse('splice_entry.py rc %d' % p.returncode)
    e = p.stdout.rstrip('\n')
    for form in ('.letE', '.lam', '.fix', '.case'):
        if form in e:
            return refuse('binder form %s in the entry text' % form)
    if e.count('[') != e.count('(.letOp') + (1 if not e.startswith('(') and e.startswith('.letOp') else 0):
        return refuse('%d brackets for %d letOps' % (e.count('['), e.count('.letOp')))
    # The outermost parenthesis was dropped by splice_entry, so the top level is an implicit group at depth 0.
    out, stack, i, n_sub = [], [0], 0, 0
    while i < len(e):
        c = e[i]
        m = re.match(r'\.var (\d+)\b', e[i:])
        if m:
            n, d = int(m.group(1)), stack[-1]
            if n >= d:
                j = n - d
                if j >= len(vals):
                    return refuse('.var %d at depth %d is past Γ₀' % (n, d))
                # the surrounding `(` `)` of `(.var n)` stay; the value replaces `.var n` and drops its own outer parens
                out.append(vals[j][1:-1])
                n_sub += 1
            else:
                out.append(m.group(0))
            i += len(m.group(0))
            continue
        if c == '(':
            stack.append(stack[-1])
        elif c == ')':
            stack.pop()
        elif c == ']':
            # a letOp's argument list closed: its continuation (the rest of this group) is under one more binder
            stack[-1] += 1
        out.append(c)
        i += 1
    r = ''.join(out)
    if len(stack) != 1:
        return refuse('unbalanced parentheses')
    print(r)
    print('splice_entry_cv: Γ₀ = %s, %d variable(s) closed' % (gamma, n_sub), file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
