#!/usr/bin/env python3
"""hb_profile.py — a per-declaration heartbeat profile of green proof files (STATUS-vir row 588 stage 0b, a measurement).

usage: python3 -I tools/hb_profile.py NS OUT.lean MODULE [MODULE ...]     (paths from this file's location; OUT under attempts/)

Writes an audit file that imports the LAST module (which must import the others) and Mathlib.Util.CountHeartbeats, and re-elaborates
every `theorem` and `example` of the modules, in order, each VERBATIM (docstring included) under `#count_heartbeats in`, inside
`namespace Brownfield.<NS>.HB`. Nothing in a proof is changed and nothing is renamed: a copy's own name lives in .HB, and every other
name resolves as in the source (the source namespace encloses .HB). `def`s are not copied (the copies use the sources' own).
`section`/`variable`/`end` lines are copied so section variables bind as in the source, and so are `include`/`omit` lines (row
589: SrcAv's `include hb hLb`; without it a copy's proof cannot name hb). `macro`, `syntax` and `macro_rules` items are NOT copied:
a non-local one is global once its module is imported, and a copy would declare a second parser for the same token. A MODULE in a
subdirectory is named with a slash (S2B/SrcAv) and imported with dots. Each module's leading `open` lines are taken
from the source: when every module has the same ones they open the namespace once; otherwise each module's copies sit in their own
`section` that opens exactly that module's lines (a generated port opens different source names per file).
`#count_heartbeats in` runs its command under `maxHeartbeats 0` and reports the command's heartbeats in units of 1000 (the units of
`maxHeartbeats`, 200000). ⛔ It does NOT set `Elab.async false` (Mathlib/Util/CountHeartbeats.lean: only `guard_min_heartbeats`
does), and this toolchain elaborates a theorem's proof in a separate task, so without it a reading is the HEADER only: bf-283 read
max 321 over these files, while row 536's b18 with two DO16 trips had timed out at 200000. So the file sets `Elab.async false`
once, after the imports: each proof is then elaborated inside the counted command.
The count is then elaboration AND the kernel's check (bf-284: four readings over 200000 in files that build green at 200000).
`--skip-kernel` adds `set_option debug.skipKernelTC true` (a MEASUREMENT ONLY, unsound by design, and only in an attempts/ file) so
a reading is the elaboration alone, which is what `maxHeartbeats` bounds; the difference between the two profiles is the kernel's.
The split is tools/cv_port.py's (checked lossless there). Refuses (rc 2) on an existing OUT.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def _engine():
    spec = importlib.util.spec_from_file_location('cv_port', os.path.join(HERE, 'cv_port.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def main(argv):
    if len(argv) < 4:
        print(__doc__, file=sys.stderr)
        return 2
    skipk = '--skip-kernel' in argv
    argv = [a for a in argv if a != '--skip-kernel']
    ns, out, mods = argv[1], argv[2], argv[3:]
    if skipk and not out.startswith('attempts/'):
        print('hb_profile: REFUSED, --skip-kernel writes only under attempts/', file=sys.stderr)
        return 2
    eng = _engine()
    # a generated port carries `set_option … in` before a declaration (cv_port's entry equation); the split takes it as its own
    # item, and it is joined to the item after it below, so the copy keeps it (without it eAv'_eq runs at the default depth)
    eng.STARTS = eng.STARTS + ('set_option ',)
    # row 589: a file with tactic macros and `include` (SrcAv) split; HEAD's tool refused it at its first `macro` line
    eng.STARTS = eng.STARTS + ('macro ', 'macro_rules', 'syntax ', 'include ', 'omit ')
    bf = os.path.join(os.path.dirname(HERE), 'Brownfield')
    root = os.path.dirname(HERE)
    outp = os.path.join(root, out)
    if os.path.exists(outp):
        print('hb_profile: REFUSED, %s exists' % out, file=sys.stderr)
        return 2
    chunks, allopens, n = [], [], 0
    names = []
    for m in mods:
        try:
            opens, texts, _ = eng.split(os.path.join(bf, m + '.lean'), ns)
        except eng.Refused as e:
            print('hb_profile: REFUSED, %s' % e, file=sys.stderr)
            return 2
        allopens.append([x for x in opens if x != ''])
        body = ['-- from Brownfield/%s.lean' % m]
        chunks.append(body)
        pre = ''
        for t in texts:
            if re.fullmatch(r'set_option \S+ \S+ in', t):
                if pre:
                    print('hb_profile: REFUSED, %s: two `set_option … in` lines in a row' % m, file=sys.stderr)
                    return 2
                pre = t + '\n'
                continue
            k = eng.kind_of(t)
            code = eng.strip_comments(t).lstrip()
            if code.startswith(('include ', 'omit ')):
                k = 'include'
            elif code.startswith(('macro ', 'macro_rules', 'syntax ')):
                k = 'macro'
            if pre and k not in ('theorem', 'example'):
                print('hb_profile: REFUSED, %s: `set_option … in` before a %s' % (m, k), file=sys.stderr)
                return 2
            if k in ('section', 'variable', 'end', 'include'):
                body.append(t)
            elif k in ('theorem', 'example'):
                body.append('#count_heartbeats in\n' + pre + t)
                names.append('%s:%s' % (m, eng.name_of(t) or 'example'))
                n += 1
            pre = ''
        body.append('')
    same = all(o == allopens[0] for o in allopens)
    opens0 = allopens[0] if same else []
    body = []
    for o, ch in zip(allopens, chunks):
        if same:
            body.extend(ch)
        else:
            body.extend([ch[0], 'section'] + o + ch[1:-1] + ['end', ''])
    txt = ('/-\n  GENERATED by tools/hb_profile.py (a measurement; STATUS-vir row 588 stage 0b). Do not edit; regenerate.\n'
           '  Every theorem and example of %s, verbatim, each under `#count_heartbeats in` (%d declarations).\n-/\n') % (
        ', '.join(mods), n)
    txt += 'import Brownfield.%s\nimport Mathlib.Util.CountHeartbeats\n\n' % mods[-1].replace('/', '.')
    txt += '-- each proof inside its counted command (without this, `#count_heartbeats in` reads the header only: bf-283)\n'
    txt += 'set_option Elab.async false\n\n'
    if skipk:
        txt += ('-- ⛔ A MEASUREMENT ONLY, UNSOUND BY DESIGN: the kernel does not check these copies, so each reading is the\n'
                '-- elaboration alone (what maxHeartbeats bounds). Nothing here is a proof of anything.\n'
                'set_option debug.skipKernelTC true\n\n')
    txt += 'namespace Brownfield.%s.HB\n' % ns + ''.join(x + '\n' for x in opens0) + '\n'
    txt += '\n'.join(body).rstrip('\n') + '\n\nend Brownfield.%s.HB\n' % ns
    with open(outp, 'x', encoding='utf-8') as f:
        f.write(txt)
    print('wrote %s: %d declarations, %d lines' % (out, n, txt.count('\n')))
    for x in names:
        print('  ' + x)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
