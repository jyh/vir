#!/usr/bin/env python3
"""public_text_rebuild.py: row 1166 (PREDICTIONS-PUBLIC-TEXT-REBUILD.md). The Lean library of this layer was built from the
text as it stood before the history was reworded for publication; this tool says which library modules the rewording
changed, which import one, and scores a build of them on the published text against the logs of the old one.
usage (from brownfield/):
  python3 -I -B tools/public_text_rebuild.py list               the changed modules, the modules that import one, the canary
  python3 -I -B tools/public_text_rebuild.py targets            the same module names on one line, for the build
  python3 -I -B tools/public_text_rebuild.py expect LOGDIR N    per module: its green log before bf-N and its own axiom lines
  python3 -I -B tools/public_text_rebuild.py canary NEWLOG      rc 0: EXIT=0, no error, NO `Built` line, the canary Replayed
  python3 -I -B tools/public_text_rebuild.py canary2 NEWLOG     rc 0: EXIT=0, no error, the ONLY `Built` lines are EXTRA's, its importers Replayed
  python3 -I -B tools/public_text_rebuild.py score LOGDIR NEWLOG   rc 0 only if RB1, RB2 and RB3 hold
  python3 -I -B tools/public_text_rebuild.py selftest LOGDIR NEWLOG   five wrong copies of NEWLOG, each must score rc 1
  python3 -I -B tools/public_text_rebuild.py targets2 FIRSTLOG  (the second pin) the targets without the modules that FIRSTLOG names as failed
  python3 -I -B tools/public_text_rebuild.py score2 LOGDIR FIRSTLOG NEWLOG   rc 0 only if RB5, RB6 and RB7 hold and at least one module was compared; the green logs are those before FIRSTLOG
WHAT IS READ AND WHAT IS TYPED. The changed modules are READ: the paths of SHA256-MAP-2.tsv under Brownfield/, and for each
the file in this tree must have the `new sha256` of one of its rows (else refused: this tree is not the published text).
ONE name is typed, EXTRA: `K7.TimeSim` (../k7, a root of this project's second library) was reworded by an earlier
landing, and the build tree held its old text too; the map of this layer does not list it. The modules that import a
changed one are read from the `import` lines of the files under Brownfield/.
LIMITS. A module's "green log" is the last log before the new one that ends `saltbuild EXIT=0` and prints an axiom line of
the module; a module that no such log names has no line to compare and is listed. `score2` refuses a folder with nothing
to compare, not one that holds only some of the earlier logs: read the two counts. An axiom line is compared with its
continuation lines up to the closing bracket. The files under attempts/ and s4/ are not modules of the library and are
not built here: 68 and 1 of them were reworded too, and this tool says nothing of them."""
import collections
import hashlib
import os
import re
import sys
import tempfile

EXTRA = ['K7.TimeSim']
MAP = 'SHA256-MAP-2.tsv'
ERR = re.compile(r':[0-9]+:[0-9]+: error(\([^)]*\))?:|^error: .*:[0-9]+:[0-9]+:', re.M)
BUILT = re.compile(r'^\S+ \[\d+/\d+\] Built (\S+)', re.M)
REPLAYED = re.compile(r'^\S+ \[\d+/\d+\] Replayed (\S+)', re.M)


def changed():
    rows = collections.defaultdict(set)
    for l in open(MAP, encoding='utf-8').read().split('\n'):
        c = l.split('\t')
        if len(c) == 4 and re.fullmatch(r'[0-9a-f]{64}', c[2]):
            rows[c[0]].add(c[2])
    out = []
    for p in sorted(rows):
        if not p.startswith('brownfield/Brownfield/'):
            continue
        q = p[len('brownfield/'):]
        h = hashlib.sha256(open(q, 'rb').read()).hexdigest()
        if h not in rows[p]:
            sys.exit(f'REFUSED: {q} has sha256 {h[:16]}, which is no `new sha256` of its rows: not the published text')
        out.append(q[:-5].replace('/', '.'))
    return out, len(rows)


def graph():
    mods = {}
    for d, ds, fs in os.walk('Brownfield'):
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(d, f)
                mods[p[:-5].replace('/', '.')] = p
    imp = {}
    for m, p in mods.items():
        imp[m] = set(re.findall(r'^\s*(?:public\s+)?import\s+(\S+)', open(p, encoding='utf-8').read(), re.M))
    return mods, imp


def plan():
    ch, npaths = changed()
    mods, imp = graph()
    rev = collections.defaultdict(set)
    for m, s in imp.items():
        for x in s:
            rev[x].add(m)
    seen = set(ch) | set(EXTRA); todo = list(seen)
    while todo:
        for y in rev.get(todo.pop(), ()):
            if y not in seen:
                seen.add(y); todo.append(y)
    deps = sorted(seen - set(ch) - set(EXTRA))
    down = {}
    def closure(m):
        if m not in down:
            down[m] = {m}
            for x in imp.get(m, ()):
                if x in mods:
                    down[m] |= closure(x)
        return down[m]
    # the canary: an unchanged module that reaches no changed one and not EXTRA, with the fewest modules of this library under it
    cand = sorted((len(closure(m)), m) for m in mods if m not in seen and not (closure(m) & seen)
                  and not any(x in EXTRA for y in closure(m) for x in imp.get(y, ())))
    return ch, deps, cand[0], npaths, mods


def text(p):
    return open(p, encoding='utf-8', errors='replace').read()


def exit_of(t):
    e = re.findall(r'^saltbuild EXIT=(\d+)', t, re.M)
    return int(e[-1]) if e else None


def own(t, path):
    """the axiom messages of one file in a log, each with its continuation lines"""
    pre = f'info: {path}:'
    out = []; ls = t.split('\n'); i = 0
    while i < len(ls):
        l = ls[i]
        if l.startswith(pre) and ('depends on axioms' in l or 'does not depend on any axioms' in l):
            m = l
            while '[' in m and ']' not in m and i + 1 < len(ls):
                i += 1; m += '\n' + ls[i]
            out.append(m)
        i += 1
    return out


def asked(t):
    """the targets that the log's header line names (logged-build.sh writes it before the build)"""
    g = re.search(r'^logged-build: mode=build \S+ \S+ targets=(\S+) ', t, re.M)
    return set(g.group(1).split(',')) if g else set()


def num(name):
    g = re.fullmatch(r'bf-(\d+)\.log', os.path.basename(name))
    return int(g.group(1)) if g else None


def green(logdir, n, paths):
    """for each path: (log name, its own axiom lines) from the last green log numbered below n that prints one"""
    want = dict.fromkeys(paths)
    names = sorted((x for x in os.listdir(logdir) if num(x) is not None and num(x) < n), key=num, reverse=True)
    for x in names:
        if all(v is not None for v in want.values()):
            break
        t = text(os.path.join(logdir, x))
        if exit_of(t) != 0:
            continue
        for p in want:
            if want[p] is None and f'info: {p}:' in t:
                o = own(t, p)
                if o:
                    want[p] = (x, o)
    return want


def score(logdir, newlog, quiet=False):
    ch, deps, _, _, mods = plan()
    t = text(newlog); n = num(newlog); bad = []
    say = (lambda *a: None) if quiet else print
    if exit_of(t) != 0:
        bad.append(f'RB1: the EXIT line is {exit_of(t)}')
    ne = len(ERR.findall(t))
    if ne:
        bad.append(f'RB1: {ne} error lines')
    built = BUILT.findall(t); want = sorted(ch)   # EXTRA is built by the second canary's run, before this one
    if sorted(built) != want:
        bad.append(f'RB2: Built lines {len(built)} (distinct {len(set(built))}), wanted exactly the {len(want)}; '
                   f'not built: {sorted(set(want) - set(built))[:6]}; built beyond: {sorted(set(built) - set(want))[:6]}')
    # a module with no stored message has no Replayed line, so "not built" is read from the Built lines and the targets asked
    miss = sorted(set(ch + deps) - asked(t))
    if miss or 'Build completed successfully' not in t:
        bad.append(f'RB1: the log\'s header does not name {len(miss)} of the {len(ch) + len(deps)} targets {miss[:4]}, or the build did not complete')
    rep = set(REPLAYED.findall(t))
    say(f'EXIT {exit_of(t)}; error lines {ne}; targets asked {len(asked(t))}; Built {len(built)} (wanted {len(want)}); of the {len(deps)} importing modules {len([d for d in deps if d in rep])} have a Replayed line')
    paths = [mods[m] for m in ch + deps]
    g = green(logdir, n, paths); eq = diff = none = lines = 0
    for p in paths:
        new = own(t, p)
        if g[p] is None:
            none += 1
            if new:
                bad.append(f'RB3: {p} prints {len(new)} axiom lines and no green log has one')
            continue
        if new == g[p][1]:
            eq += 1; lines += len(new)
        else:
            diff += 1; bad.append(f'RB3: {p} DIFFERENT from {g[p][0]} ({len(g[p][1])} lines there, {len(new)} here)')
    say(f'own axiom lines: {eq} modules EQUAL ({lines} lines), {diff} DIFFERENT, {none} with no axiom line in any green log')
    for b in bad:
        say('NOT OK:', b)
    say(f'PUBLIC-TEXT-REBUILD {"ok" if not bad else "NOT ok"} {os.path.basename(newlog)}')
    return 1 if bad else 0


def main(a):
    if a[:1] == ['list'] and len(a) == 1:
        ch, deps, can, npaths, mods = plan()
        print(f'paths in {MAP}: {npaths}; of them library modules under Brownfield/, each with the published sha256: {len(ch)}')
        print(f'typed beside them: {" ".join(EXTRA)}')
        print(f'modules that import a changed one (and are not changed): {len(deps)}: {" ".join(deps)}')
        print(f'the canary: {can[1]} ({can[0]} modules of this library under it, itself counted; none changed)')
        return 0
    if a[:1] == ['targets'] and len(a) == 1:
        ch, deps, _, _, _ = plan()
        print(' '.join(sorted(ch + deps)))
        return 0
    if a[:1] == ['expect'] and len(a) == 3:
        ch, deps, _, _, mods = plan()
        g = green(a[1], int(a[2]), [mods[m] for m in ch + deps]); tot = 0; none = []
        for m in sorted(ch + deps):
            v = g[mods[m]]
            if v is None:
                none.append(m); continue
            tot += len(v[1])
            print(f'{m}\t{"changed" if m in ch else "imports one"}\t{v[0]}\t{len(v[1])}\t{hashlib.sha256(chr(10).join(v[1]).encode()).hexdigest()[:16]}')
        print(f'modules {len(ch) + len(deps)}; with a green log {len(ch) + len(deps) - len(none)}, {tot} own axiom lines; with none: {len(none)}: {" ".join(none)}')
        return 0
    if a[:1] == ['canary'] and len(a) == 2:
        t = text(a[1]); b = BUILT.findall(t); ne = len(ERR.findall(t)); can = plan()[2][1]
        done = 'Build completed successfully' in t   # the canary has no stored message, so it prints no Replayed line
        ok = exit_of(t) == 0 and ne == 0 and not b and asked(t) == {can} and done
        print(f'EXIT {exit_of(t)}; error lines {ne}; Built lines {len(b)} {b[:5]}; the one target asked is {can}: {asked(t) == {can}}; completed: {done}')
        print(f'CANARY {"ok" if ok else "NOT ok"} {os.path.basename(a[1])}')
        return 0 if ok else 1
    if a[:1] == ['canary2'] and len(a) == 2:
        t = text(a[1]); b = BUILT.findall(t); ne = len(ERR.findall(t)); _, imp = graph(); rp = set(REPLAYED.findall(t))
        users = sorted(m for m, s in imp.items() if set(EXTRA) & s)
        ok = exit_of(t) == 0 and ne == 0 and sorted(b) == sorted(EXTRA) and bool(users) and all(u in rp for u in users) and asked(t) == set(users)
        print(f'EXIT {exit_of(t)}; error lines {ne}; Built lines {len(b)} {b[:5]}; importers of {" ".join(EXTRA)}: {" ".join(users)}; Replayed: {[u in rp for u in users]}')
        print(f'CANARY2 {"ok" if ok else "NOT ok"} {os.path.basename(a[1])}')
        return 0 if ok else 1
    if a[:1] == ['score'] and len(a) == 3:
        return score(a[1], a[2])
    # THE SECOND PIN: the first list of targets was "everything that imports a changed module", and that took in files that
    # do not build as committed (two reds by design, and one kept as the record of a miss). The second list is the first without the modules that the first build's log names as failed.
    if a[:1] in (['targets2'], ['score2']) and len(a) in (2, 4):
        ch, deps, _, _, mods = plan(); first = text(a[-2] if a[0] == 'score2' else a[1])
        failed = sorted(set(re.findall(r'^- (\S+)$', first, re.M)))
        assert failed and all(f in deps for f in failed), ('the failed modules of the first build are not importing modules', failed)
        t2 = sorted(set(ch + deps) - set(failed))
        if a[0] == 'targets2':
            print(' '.join(t2)); return 0
        t = text(a[3]); bad = []; b = BUILT.findall(t); ne = len(ERR.findall(t))
        if exit_of(t) != 0 or ne or 'Build completed successfully' not in t:
            bad.append(f'RB5: EXIT {exit_of(t)}, {ne} error lines, or the build did not complete')
        if asked(t) != set(t2):
            bad.append(f'RB5: the targets asked are not the {len(t2)}')
        if b:
            bad.append(f'RB6: {len(b)} Built lines {b[:4]}')
        paths = [mods[m] for m in t2]; g = green(a[1], num(a[2]), paths); eq = lines = diff = none = 0
        for p in paths:
            if g[p] is not None:
                if own(t, p) == g[p][1]:
                    eq += 1; lines += len(g[p][1])
                else:
                    diff += 1; bad.append(f'RB7: {p} DIFFERENT from {g[p][0]}')
            else:
                none += 1
        if eq + diff == 0:   # a LOGDIR with no green log compared nothing, and this mode said ok (a non-author read, 2026-12-24)
            bad.append(f'RB7: no module has a green log before {os.path.basename(a[2])} in {a[1]}: nothing was compared')
        print(f'targets {len(t2)} (without {" ".join(failed)}); EXIT {exit_of(t)}; error lines {ne}; Built {len(b)}; '
              f'own axiom lines against the green logs before {os.path.basename(a[2])}: {eq} modules EQUAL ({lines} lines), {diff} DIFFERENT, {none} with no green log')
        for x in bad:
            print('NOT OK:', x)
        print(f'PUBLIC-TEXT-REBUILD-2 {"ok" if not bad else "NOT ok"} {os.path.basename(a[3])}')
        return 1 if bad else 0
    if a[:1] == ['selftest'] and len(a) == 3:
        t = text(a[2]); ch, deps, _, _, mods = plan(); red = 0; arms = []
        b = BUILT.search(t); first = next((l for l in t.split('\n') if l.startswith('info: Brownfield/') and 'depends on axioms: [' in l), None)
        assert b and first, 'the log has no Built line or no axiom line to change'
        rp = set(REPLAYED.findall(t)); d0 = next(d for d in deps if d in rp)
        arms.append(('a Built line taken out', t.replace(b.group(0), b.group(0).replace('Built', 'Replayed'), 1)))
        arms.append(('an importing module Built', re.sub(r'Replayed ' + re.escape(d0) + r'\b', 'Built ' + d0, t, count=1)))
        arms.append(('one axiom list changed', t.replace(first, first.replace('axioms: [', 'axioms: [sorryAx, ', 1), 1)))
        arms.append(('the EXIT line 1', re.sub(r'^saltbuild EXIT=0', 'saltbuild EXIT=1', t, flags=re.M)))
        arms.append(('an error line', t + f'\nerror: {mods[ch[0]]}:1:0: planted\n'))
        with tempfile.TemporaryDirectory() as T:
            p = os.path.join(T, os.path.basename(a[2]))
            for name, s in arms:
                assert s != t, name
                open(p, 'w', encoding='utf-8').write(s)
                r = score(a[1], p, quiet=True); red += r
                print(f'  {name}: rc {r}')
        r0 = score(a[1], a[2], quiet=True)
        print(f'PUBLIC-TEXT-REBUILD-SELFTEST wrong copies refused {red} of {len(arms)}; the log itself rc {r0}')
        return 0 if red == len(arms) and r0 == 0 else 1
    sys.exit(__doc__)


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
