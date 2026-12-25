#!/usr/bin/env python3
"""mk_repoint_thin.py — STATUS-vir row 580 (part a): re-point stages 1–4 from the FAT B chain to the THIN one, by script.

usage: python3 -I tools/mk_repoint_thin.py --plan    (run from brownfield/; prints the population and every edit, writes nothing)
       python3 -I tools/mk_repoint_thin.py           (rewrites the population's files IN PLACE; refuses unless each is clean in git)

POPULATION (derived, never listed by hand): every module under Brownfield/ that is not itself a chain file and whose import
closure reaches a FAT chain module (Brownfield.S2B.{Sim2B, S2B, NoOvfB, ComposeB, NoOvfSrcB}).
EDITS, and nothing else:
  1. `import Brownfield.S2B.<X>B` → `import Brownfield.S2B.<X>T` for X in the fat chain;
  2. in code (never in comments), every identifier token that is one of row 578's 60 kept VIRC names `k`, begins with `k.`, or
     is `VIRC.k…`, → `VIRC.B.k…` (tools/mk_s3b_thin.py's rewrite; a token after `.` is never touched).
Every non-kept fat name is the ORIGINAL's name with the original's statement (its statement names no typing), so it needs no edit.
After the write, the population's closures must reach no fat module (checked and printed).
"""
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_s3b_thin as R   # noqa: E402

FAT = ['Sim2B', 'S2B', 'NoOvfB', 'ComposeB', 'NoOvfSrcB']
CHAIN = set(FAT) | {'Sim2T', 'S2T', 'NoOvfT', 'ComposeT', 'NoOvfSrcT', 'TypingB', 'TypingBCheck', 'InferB', 'LoaderB'}


def modules():
    out = {}
    for root, _, fs in os.walk('Brownfield'):
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(root, f)
                out[p[:-5].replace('/', '.')] = p
    return out


def imports(p):
    return [ln.split()[1] for ln in open(p, encoding='utf-8') if ln.startswith('import ')]


def reaches_fat(mod, mods, memo):
    if mod in memo:
        return memo[mod]
    memo[mod] = False
    r = False
    for i in imports(mods[mod]) if mod in mods else []:
        if i.startswith('Brownfield.S2B.') and i.split('.')[-1] in FAT:
            r = True
        elif i in mods and reaches_fat(i, mods, memo):
            r = True
    memo[mod] = r
    return r


def main():
    plan = '--plan' in sys.argv
    kv = R.kept_virc()
    mods = modules()
    memo = {}
    pop = sorted(m for m in mods if m.split('.')[-1] not in CHAIN and reaches_fat(m, mods, memo))
    print('kept VIRC names: %d; Brownfield modules: %d; population (reaching the fat chain, not chain files): %d'
          % (len(kv), len(mods), len(pop)))
    new = {}
    ti = tr = 0
    for m in pop:
        p = mods[m]
        t = open(p, encoding='utf-8').read()
        n_imp = 0
        lines = t.split('\n')
        for i, ln in enumerate(lines):
            if ln.startswith('import Brownfield.S2B.') and ln.split()[1].split('.')[-1] in FAT:
                tok = ln.split()[1]
                lines[i] = ln.replace(tok, tok[:-1] + 'T', 1)
                n_imp += 1
        t2, c = R.rewrite('\n'.join(lines), kv)
        new[m] = (p, t2)
        ti += n_imp
        tr += sum(c.values())
        print('%-34s imports=%d rewrites=%d %s' % (m, n_imp, sum(c.values()), ' '.join('%s:%d' % kc for kc in sorted(c.items()))))
    print('TOTAL population=%d import-edits=%d token-rewrites=%d' % (len(pop), ti, tr))
    if plan:
        return 0
    dirty = subprocess.run(['git', 'status', '--porcelain', '--'] + [new[m][0] for m in pop], capture_output=True, text=True).stdout
    if dirty.strip():
        raise SystemExit('REFUSED: population files are not clean in git:\n' + dirty)
    for m in pop:
        p, t2 = new[m]
        with open(p, 'w', encoding='utf-8') as f:
            f.write(t2)
    memo = {}
    left = [m for m in pop if reaches_fat(m, modules(), memo)]
    print('after write: population modules still reaching the fat chain: %d %s' % (len(left), left))
    return 0 if not left else 1


if __name__ == '__main__':
    sys.exit(main())
