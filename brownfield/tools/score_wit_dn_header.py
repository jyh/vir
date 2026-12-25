#!/usr/bin/env python3
"""score_wit_dn_header.py — STATUS-vir row 879: score PREDICTIONS-DN-X86-WIT-HEADER from the artifacts alone.

usage: python3 -I tools/score_wit_dn_header.py PIN
  PIN: the sha that pinned the predictions (the four files' OLD bytes are read there with `git show PIN:path`).

Every expected value is DERIVED from an older artifact, never typed: the probe's axiom rows from bf-984 (the probe's green log
at row 855), each library module's axiom rows from the newest earlier log that BUILT it, the reds' error sites from bf-986 and
bf-987 (their logs of record at row 855). Prints one line per check, `HOLDS` or `FAILS`, and exits 0 only if every check holds.
Error sites are read in BOTH orders (`path:L:C: error…` and `error: path:L:C:`); a log's verdict is its LAST `saltbuild EXIT=`.
"""
import difflib
import os
import re
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
LOGS = os.path.join(HERE, 'logs')
PROBE, LIB, REDL, REDS = ('attempts/WitDnProbe.lean', 'Brownfield/S2B/X86WitDn.lean', 'attempts/X86WitDnRedL.lean',
                          'attempts/X86WitDnRedS.lean')
FOUR = [LIB, PROBE, REDL, REDS]
MODS = ['Brownfield.S2B.X86WitDn', 'Brownfield.S2B.X86WitDnRun', 'Brownfield.S2B.X86WitDnGround', 'Brownfield.S2B.X86WitDnMain',
        'Brownfield.S2B.X86VersionsDnM2Wit']
NEW = {'probe': 'bf-1063', 'lib': 'bf-1064', 'redl': 'bf-1065', 'reds': 'bf-1066'}
# A dry drive before the builds exist: SCORE_NEW='probe=bf-984,lib=bf-985,…' scores older logs in their place (never of record).
NEW.update(dict(kv.split('=', 1) for kv in os.environ.get('SCORE_NEW', '').split(',') if kv))
OLD = {'probe': 'bf-984', 'redl': 'bf-986', 'reds': 'bf-987'}
PLACE = re.compile(r'%\([A-Za-z0-9_]+\)[ds]')
ABORT = ('deep recursion', 'PANIC', '(deterministic) timeout', 'maxHeartbeats', 'Stack overflow', 'out of memory')
ok = True


def say(tag, good, text):
    global ok
    ok = ok and good
    print('%s %s: %s' % (tag, 'HOLDS' if good else 'FAILS', text))


def log(name):
    return open(os.path.join(LOGS, name + '.log'), encoding='utf-8', errors='replace').read()


def exit_of(t):
    m = re.findall(r'^saltbuild EXIT=(\d+)$', t, re.M)
    return int(m[-1]) if m else None


def sites(t, path):
    """(L, C) of every error naming PATH, in both orders; plus the count of `^error:` lines naming no position."""
    p = re.escape(path)
    a = [(int(l), int(c)) for l, c in re.findall(r'^%s:(\d+):(\d+): error(?:\([^)]*\))?:' % p, t, re.M)]
    b = [(int(l), int(c)) for l, c in re.findall(r'^error: %s:(\d+):(\d+):' % p, t, re.M)]
    bare = len([x for x in re.findall(r'^error:.*$', t, re.M) if not re.match(r'error: \S+:\d+:\d+:', x)])
    return sorted(a + b), bare


def all_errors(t):
    return len(re.findall(r':\d+:\d+: error(?:\([^)]*\))?:', t)) + len(re.findall(r'^error: .*:\d+:\d+:', t, re.M))


def axiom_rows(t, path):
    """Each `#print axioms` result naming PATH (with or without `info: `), its wrapped continuation lines joined. PATH None: an
    AUDIT log's own file, whose rows print BARE (`'name' depends on axioms: …`, no path; bf-984), while its imports' replayed
    rows carry `info: path:L:C:`."""
    lines = t.split('\n')
    out = []
    if path is None:
        head = re.compile(r"^'[^']+' (?:depends on axioms|does not depend on any axioms)")
    else:
        head = re.compile(r'^(?:info: )?%s:\d+:\d+: .*(?:depends on axioms|does not depend on any axioms)' % re.escape(path))
    for i, ln in enumerate(lines):
        if head.match(ln):
            row = ln
            j = i + 1
            while j < len(lines) and lines[j].startswith(' ') and ']' not in row:
                row += ' ' + lines[j].strip()
                j += 1
            out.append(row[len('info: '):] if row.startswith('info: ') else row)
    return out


def sorries(t):
    return len(re.findall(r"declaration uses 'sorry'", t))


def newest_built(mod, below):
    best = None
    for f in os.listdir(LOGS):
        m = re.match(r'^bf-(\d+)\.log$', f)
        if not m or int(m.group(1)) >= below:
            continue
        t = log(f[:-4])
        if re.search(r'Built %s(?: |$)' % re.escape(mod), t, re.M) and exit_of(t) == 0:
            if best is None or int(m.group(1)) > best:
                best = int(m.group(1))
    return 'bf-%d' % best if best is not None else None


def git_show(pin, path):
    return subprocess.run(['git', '-C', HERE, 'show', '%s:brownfield/%s' % (pin, path)], capture_output=True, text=True,
                          check=True).stdout


def changed_lines(a, b):
    sm = difflib.SequenceMatcher(None, a.split('\n'), b.split('\n'), autojunk=False)
    ls = []
    for op, i1, i2, j1, j2 in sm.get_opcodes():
        if op != 'equal':
            if op != 'replace' or i2 - i1 != j2 - j1:
                return None
            ls += list(range(i1 + 1, i2 + 1))
    return ls


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    pin = argv[1]
    # H1 the probe: green, no error, no sorry, its six axiom rows as bf-984's
    t, o = log(NEW['probe']), log(OLD['probe'])
    s, bare = sites(t, PROBE)
    ra, ro = axiom_rows(t, None), axiom_rows(o, None)
    say('H1', exit_of(t) == 0 and all_errors(t) == 0 and bare == 0 and sorries(t) == 0 and ra == ro and len(ro) == 6,
        '%s EXIT=%s errors=%d bare=%d sorry=%d; axiom rows %d, equal to %s\'s %d: %s'
        % (NEW['probe'], exit_of(t), all_errors(t), bare, sorries(t), len(ra), OLD['probe'], len(ro), ra == ro))
    # H2 the library: every module of the closure BUILT, green, no error, no sorry, each one's axiom rows as its last build's
    t = log(NEW['lib'])
    built = [m for m in MODS if re.search(r'Built %s(?: |$)' % re.escape(m), t, re.M)]
    per = []
    same = True
    for m in MODS:
        path = m.replace('.', '/') + '.lean'
        prev = newest_built(m, int(NEW['lib'][3:]))
        a, b = axiom_rows(t, path), axiom_rows(log(prev), path) if prev else None
        same = same and prev is not None and a == b
        per.append('%s %d vs %s %s' % (m.split('.')[-1], len(a), prev, 'equal' if a == b else 'DIFFER'))
    say('H2', exit_of(t) == 0 and all_errors(t) == 0 and sorries(t) == 0 and len(built) == len(MODS) and same,
        '%s EXIT=%s errors=%d sorry=%d; Built %d of %d; axiom rows: %s'
        % (NEW['lib'], exit_of(t), all_errors(t), sorries(t), len(built), len(MODS), '; '.join(per)))
    # H3, H4 the reds: each at its row-855 sites exactly, no abort
    for tag, key, path in (('H3', 'redl', REDL), ('H4', 'reds', REDS)):
        t, o = log(NEW[key]), log(OLD[key])
        sn, bn = sites(t, path)
        so, bo = sites(o, path)
        ab = [w for w in ABORT if w in t]
        say(tag, exit_of(t) == 1 and sn == so and bn == 0 and all_errors(t) == len(sn) and not ab and len(so) > 0,
            '%s EXIT=%s sites %s, %s\'s %s; other errors %d; aborts %s'
            % (NEW[key], exit_of(t), sn, OLD[key], so, all_errors(t) - len(sn), ab or 'none'))
    # H5 no placeholder at HEAD in the four; at the pin each carries the SAME nonzero count (the control: 7 on 3 lines, read by
    # this tool's dry drive at the pin, not typed into the check); the brownfield tree's .lean population at HEAD
    head = {p: len(PLACE.findall(open(os.path.join(HERE, p), encoding='utf-8').read())) for p in FOUR}
    old = {p: len(PLACE.findall(git_show(pin, p))) for p in FOUR}
    pop = subprocess.run(['git', '-C', HERE, 'grep', '-l', '-E', r'%\([A-Za-z0-9_]+\)[ds]', '--', '*.lean'],
                         capture_output=True, text=True).stdout.split()
    say('H5', all(v == 0 for v in head.values()) and len(set(old.values())) == 1 and min(old.values()) > 0 and pop == [],
        'placeholders at HEAD %s; at the pin %s; .lean files carrying one at HEAD: %d'
        % (sorted(head.values()), sorted(old.values()), len(pop)))
    # H6 the four differ from the pin's bytes at the header lines only (probe 3-5; promoted files 2-5)
    want = {PROBE: [3, 4, 5], LIB: [2, 3, 4, 5], REDL: [2, 3, 4, 5], REDS: [2, 3, 4, 5]}
    got = {p: changed_lines(git_show(pin, p), open(os.path.join(HERE, p), encoding='utf-8').read()) for p in FOUR}
    say('H6', got == want, '; '.join('%s %s' % (os.path.basename(p), got[p]) for p in FOUR))
    # H7 the promoted files name the new probe log
    g = [p for p in (LIB, REDL, REDS) if 'green at %s;' % NEW['probe'] in open(os.path.join(HERE, p), encoding='utf-8').read()]
    say('H7', len(g) == 3, '%d of 3 promoted files read "green at %s;"' % (len(g), NEW['probe']))
    print('VERDICT %s' % ('ALL HOLD' if ok else 'NOT ALL HOLD'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
