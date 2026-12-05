#!/usr/bin/env python3
"""mk_cares_versions_wit.py — STATUS-vir row 727 (PREDICTIONS-CARES-VERSIONS-X86-WIT): the closed witness of cares_versions_x86.

usage: python3 -I tools/mk_cares_versions_wit.py [--mutant] [--dry-run]     (any cwd; paths from this file's location)

Fills tools/X86WitEv.lean.template's two `@@ARGS@@` with `cares_versions_x86`'s argument list, PARSED from its own statement
(Brownfield/S2B/Item5X86Ev.lean, by mk_cares_versions_x86's binder parser): every explicit binder name, in order, is mapped to
its closed term by the table below (rc 2 on a name the table lacks or a table entry the statement lacks); the implicit x86
binders are passed by name. Writes Brownfield/S2B/X86WitEv.lean, or with --mutant attempts/X86WitEvMutR.lean (`def LQ : Nat := 3`
→ 2, the output region two bytes long). Outputs opened 'x'. Prints the red's predicted sites (roomK's and roomE's `decide`).
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import mk_cares_versions_x86 as g  # noqa: E402

SHARED = {'q0': 'q1W', 'name': 'p0Z', 'z': '1', 'Ln': '2', 'fq': 'fqW', 'fn': 'fnZ', 'hz0': 'hz0Z', 'hzL': 'hzLZ',
          'hzero': 'hzeroZ', 'hnz': 'hnzZ', 'hK': 'hKZ', 'hlab': 'hlabZ', 'hz63': 'hz63Z', 'hoff': 'hoffZ'}
HC = '(fun _ => (by decide : 1 ≤ 15))'
# per conjunct: the store side (₁, ₃ on X86WitZv's σZ; ₂, ₄ on σW) and the code side
ZSIDE = {'σ': 'σZ', 'σf': 'Store.empty', 'hP': 'regionZ', 'hd': 'dZ', 'hw': 'wfZu', 'hpl': 'plZu', 'hcl': 'clZu',
         'hnR': 'hnRZ', 'hLy': 'layZ_ok', 'hretc': 'retcZ', 'hD': 'driverCall_z', 'hlive': 'hliveZ'}
WSIDE = {'σ': 'σW', 'σf': 'Store.empty', 'hd': 'dW', 'hw': 'wfWu', 'hpl': 'plWu', 'hcl': 'clWu', 'hnR': 'hnRW',
         'hLy': 'layW_ok', 'hretc': 'retcW', 'hlive': 'hliveW'}
CONJ = {
    '₁': dict(ZSIDE, hbytes='hbytesK', hNm='needMainK', hNt='needTblK', hcanon='hcanonK', hstub='stubK',
              _impl=('CKx', 'PKx', 'layZ', 'cpuZ')),
    '₂': dict(WSIDE, hP='(regionW _ roomK)', hqR='(hqRW _ roomK)', hD='(driverCall_w _ roomK)', hbytes='hbytesW',
              hNm='needMainW', hNt='needTblW', hcanon='hcanonW', hstub='stubW', _impl=('CWx', 'PWx', 'layW', 'cpuW')),
    '₃': dict(ZSIDE, hbytes='hbytesZ', hNm='needMainZ', hNt='needTblZ', hcanon='hcanonZ', hstub='stubZ',
              _impl=('CZ', 'PZ', 'layZ', 'cpuZ')),
    '₄': dict(WSIDE, hP='(regionW _ roomE)', hqR='(hqRW _ roomE)', hD='(driverCall_w _ roomE)', hbytes='hbytesE',
              hNm='needMainE', hNt='needTblE', hcanon='hcanonE', hstub='stubE', _impl=('CEx', 'PEx', 'layW', 'cpuW')),
}
COMMON = {'hCdef': 'rfl', 'hp': 'rfl', 'hC': HC, 'hrip': 'rfl'}
LQ_OLD, LQ_MUT = 'def LQ : Nat := 3\n', 'def LQ : Nat := 2\n'


def main(argv):
    bad = []
    src = open(os.path.join(ROOT, 'Brownfield', 'S2B', 'Item5X86Ev.lean'), encoding='utf-8').read()
    m = re.search(r'^theorem cares_versions_x86 (.*?) :\n    \(\(∀', src, re.M | re.S)
    if not m:
        print('mk_cares_versions_wit: REFUSED, cares_versions_x86 not found', file=sys.stderr)
        return 2
    bs = g.binders(m.group(1))
    used = set()
    args = []
    for op, names, _, _ in bs:
        if op != '(':
            continue
        for n in names:
            k = n[-1] if n[-1] in CONJ else None
            base = n[:-1] if k else n
            if k is None:
                t = SHARED.get(n)
            else:
                t = COMMON.get(base) or CONJ[k].get(base)
            if t is None:
                bad.append('no closed term for %s' % n)
                continue
            used.add((k, base))
            args.append(t)
    for k, d in CONJ.items():
        for base in d:
            if base != '_impl' and (k, base) not in used:
                bad.append('table entry %s%s is not a binder' % (base, k))
    for n in SHARED:
        if (None, n) not in used:
            bad.append('shared entry %s is not a binder' % n)
    impl = []
    for k, d in CONJ.items():
        C, p, Ly, cpu = d['_impl']
        impl.append('(ilen%s := ilen15) (base%s := base0) (C%s := %s) (p%s := %s) (Ly%s := %s) (cpu%s := %s)'
                    % (k, k, k, C, k, p, k, Ly, k, cpu))
    if bad:
        print('mk_cares_versions_wit: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    argtxt = ' '.join(args) + '\n    ' + '\n    '.join(impl)
    tpl = open(os.path.join(HERE, 'X86WitEv.lean.template'), encoding='utf-8').read()
    if tpl.count('@@ARGS@@') != 2 or tpl.count(LQ_OLD) != 1:
        print('mk_cares_versions_wit: REFUSED, template counts %d %d' % (tpl.count('@@ARGS@@'), tpl.count(LQ_OLD)),
              file=sys.stderr)
        return 2
    out = tpl.replace('@@ARGS@@', argtxt)
    mutant = '--mutant' in argv
    if mutant:
        out = out.replace(LQ_OLD, LQ_MUT)
    lines = out.split('\n')
    for nm in ('roomK', 'roomE'):
        i = next(j for j, l in enumerate(lines) if l.startswith('theorem %s ' % nm))
        print('%s at :%d, its `decide` at col %d' % (nm, i + 1, lines[i].index('decide')))
    print('explicit args %d; X86WitEv%s %d lines %d B' % (len(args), 'MutR' if mutant else '', out.count('\n'),
                                                         len(out.encode('utf-8'))))
    if '--dry-run' in argv:
        print('DRY RUN: nothing written')
        return 0
    path = os.path.join(ROOT, 'attempts', 'X86WitEvMutR.lean') if mutant else os.path.join(ROOT, 'Brownfield', 'S2B',
                                                                                          'X86WitEv.lean')
    with open(path, 'x', encoding='utf-8') as f:
        f.write(out)
    print('wrote %s' % os.path.relpath(path, ROOT))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
