#!/usr/bin/env python3
"""STATUS-vir row 862 H1 whole (PREDICTIONS-TRIPLEH-H1, H1-8): is every RULE that DnClaim's proof reaches twinned?

POPULATION, derived, never listed: a RULE is a `theorem` in brownfield/Brownfield/ or l2/VIRL2/ whose statement (its text up
to the first `:=`) holds the token `Triple`. A rule is REACHED when its name is a token of GreenDnJ*.lean, or of a tactic macro
those files invoke (expanded to a fixpoint: `vrunVJ` → `vstepVJ` → `vstepV` …). Rules DECLARED in GreenDnJ*.lean are H2's
(regenerated with the proof text) and are listed apart. Every reached rule must be a plain name in tools/tripleh_rename.tsv.

usage: python3 -I tools/tripleh_population.py               (rc 0 iff nothing reached is untwinned)
       python3 -I tools/tripleh_population.py --drop NAME   (the control: pretend NAME has no twin; it must then read MISSING)
LIMITS: comments and string literals are stripped before tokenising (a name in prose is not a use; a first run without the
strip read `loop` from a GreenDnJ2 comment as a reached rule); names are matched by their LAST component (a qualified `Brownfield.SJ.letIteT_rule` counts as `letIteT_rule`);
a statement cut at a `let … :=` would read short; Lean core, mathlib and `example`s are not indexed.
"""
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(HERE)
_IDC = "A-Za-z0-9_'!?Ͱ-Ͽᵢ-ᵪ₀-ₜ℀-⅏"
TOKEN = re.compile(r'(?<![' + _IDC + r'.])([A-Za-z_Ͱ-Ͽ℀-⅏][' + _IDC + r'.]*)')


def code(s):
    """Comments (`/- … -/`, docstrings, `-- …`) and string literals removed: prose is not a use."""
    s = re.sub(r'/-.*?-/', ' ', s, flags=re.S)
    s = re.sub(r'--[^\n]*', ' ', s)
    return re.sub(r'"[^"\n]*"', ' ', s)


def toks(s):
    return {m.group(1).split('.')[-1] for m in TOKEN.finditer(code(s))}


def sources():
    fs = glob.glob(os.path.join(HERE, 'Brownfield', '**', '*.lean'), recursive=True)
    fs += glob.glob(os.path.join(ROOT, 'l2', 'VIRL2', '*.lean'))
    return [f for f in fs if not f.endswith('TripleH.lean')]


def main(argv):
    drop = argv[argv.index('--drop') + 1] if '--drop' in argv else None
    rules, macros = {}, {}
    for f in sources():
        text = open(f, encoding='utf-8').read()
        for m in re.finditer(r'^theorem (\S+)(.*?):=', text, flags=re.M | re.S):
            if 'Triple' in toks(m.group(2)):
                rules.setdefault(m.group(1).split('.')[-1], os.path.relpath(f, ROOT))
        lines = text.split('\n')
        for i, l in enumerate(lines):
            km = re.match(r'^(?:macro|syntax) "(\S+?) ?"', l)
            if km:
                j = i
                while j < len(lines) and lines[j].strip() != '':
                    j += 1
                macros[km.group(1)] = macros.get(km.group(1), '') + '\n'.join(lines[i:j])
    dn = sorted(glob.glob(os.path.join(HERE, 'Brownfield', 'GreenDnJ*.lean')))
    dntext = '\n'.join(open(f, encoding='utf-8').read() for f in dn)
    declared = {n.split('.')[-1] for n in re.findall(r'^theorem (\S+)', dntext, flags=re.M)}
    reach, seen = set(toks(dntext)), set()
    while True:
        new = {k for k in reach & set(macros) if k not in seen}
        if not new:
            break
        for k in new:
            seen.add(k)
            reach |= toks(macros[k])
    twinned = {l.split('\t')[0].split('.')[-1] for l in open(os.path.join(HERE, 'tools', 'tripleh_rename.tsv'),
                                                            encoding='utf-8').read().split('\n')[1:] if l}
    if drop:
        twinned.discard(drop)
    used = sorted((reach & set(rules)) - declared)
    missing = [u for u in used if u not in twinned]
    print(f'files {len(dn)} ({", ".join(os.path.basename(f) for f in dn)}); rules indexed {len(rules)}; '
          f'macros expanded {sorted(seen)}')
    print(f'H2-declared rules (regenerated with the proof text): {sorted((reach & set(rules)) & declared)}')
    print(f'reached rules {len(used)}: {used}')
    print(f'MISSING (reached, no twin) {len(missing)}: {missing}')
    print(f'twinned but not reached: {sorted(twinned - set(used) - {"Triple"})}')
    return 0 if not missing else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
