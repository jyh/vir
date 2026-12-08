#!/usr/bin/env python3
"""chain_logs.py — STATUS-vir row 916 (PRICE-CJSON PC8): the MEASURED logs of a proved chain, stage by stage, counted from the
RESULTS files that cite them. No Lean is run; nothing is typed but the chains below (stage name → its RESULTS files) and each
chain's SPAN (its first and last log), and the tool checks each span end against the citations of the stage that owns it.

usage: python3 -I tools/chain_logs.py [--selftest]     (any cwd)

THE RULE:
- A file CITES log N when its text names `bf-N`, or a range `bf-A..B`, `bf-A … bf-B`, `bf-A to bf-B`, `bf-A–B` (the forms in
  use; also `…`, `through`, and the second `bf-` optional) with A < B ≤ A + 60. A wider "range" is refused (a typo, not a run).
- A log in the chain's SPAN [first, last] belongs to the EARLIEST stage (in the chain's order) whose files cite it: a later
  file citing it is context. A log in the span cited by no file of the chain is UNCITED, printed with the module its header
  built (logged-build's `file=` or `targets=`), and counted in no stage. A NUMBER in the span with no file in logs/ is ABSENT
  (never run: RESULTS-CARES-WHOLE-S3C-2B says "bf-741 was never run"), printed with whether a chain file cites it, and counted
  in no stage, cited or not.
- SPAN CHECK: the first stage's files cite `first`, and the last stage's files cite `last`; otherwise refused.
LIMITS (printed): a citation is not a provenance record; a log both stages needed is counted once, at the earlier; the spans
are declared (their ends checked, not derived); a log's cost in hours or heartbeats is not read.
--selftest: L1 v1.1.2's x86 stages read S12 3 · S3 8 · X1/X2 5 · M C B R G 13 · main 3 (32), PRICE-MUSL-M2-X86's figures, written
by the 233rd head by hand; L2 each range form in use reads its whole range (one fixture per form); L3 a cited number with no log
is ABSENT and counted in no stage; L4 a log cited at two stages is counted once, at the earlier.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LOGS = os.path.join(ROOT, 'logs')

CHAINS = [
    ('musl v1.1.2 (dn_v2_j; rows 838-858)', (941, 994), [
        ('0A', ['RESULTS-DN-0A.md']),
        ('R: v1.1.1 refuted by a fault', ['RESULTS-DN-R.md']),
        ('H: v1.1.1 diverges', ['RESULTS-DN-H.md']),
        ('L2 S1', ['RESULTS-DN-S1A.md', 'RESULTS-DN-S1B.md']),
        ('L2 S2', ['RESULTS-DN-S2.md']),
        ('L2 S3', ['RESULTS-DN-S3.md']),
        ('L2 S4', ['RESULTS-DN-S4.md']),
        ('x86 S12', ['RESULTS-DN-S12.md']),
        ('x86 S3', ['RESULTS-DN-X86-S3P.md', 'RESULTS-DN-X86-S3B.md', 'RESULTS-DN-X86-S3D.md']),
        ('X1/X2', ['RESULTS-DN-X86-X12.md']),
        ('M C B R G', ['RESULTS-DN-X86-CODE.md', 'RESULTS-DN-X86-WIT.md', 'RESULTS-DN-X86-WITRUN.md', 'RESULTS-HEADLINE-DN-GROUND.md']),
        ('main', ['RESULTS-DN-X86-MAIN.md'])]),
    ('musl M2, the agent fix (dn_m2_j; rows 863-882)', (1021, 1062), [
        ('SPEC', ['RESULTS-MUSL-M2-SPEC.md']),
        ('L2 term + total', ['RESULTS-MUSL-M2-TERM.md']),
        ('L2 versions vs v1.1.1', ['RESULTS-MUSL-M2-VERSIONS.md']),
        ('x86 S12', ['RESULTS-DN-M2-S12.md']),
        ('x86 S3', ['RESULTS-DN-M2-X86-S3P.md', 'RESULTS-DN-M2-X86-S3B.md', 'RESULTS-DN-M2-X86-S3D.md']),
        ('X1/X2', ['RESULTS-DN-M2-X86-X12.md']),
        ('M C B R G', ['RESULTS-DN-M2-X86-CODE.md', 'RESULTS-DN-M2-X86-WIT.md', 'RESULTS-DN-M2-X86-WITRUN.md',
                       'RESULTS-HEADLINE-DN-M2-GROUND.md']),
        ('main', ['RESULTS-DN-M2-X86-MAIN.md']),
        ('versions vs v1.1.2 (L2, x86, witness)', ['RESULTS-MUSL-M2-VERSIONS-V112.md', 'RESULTS-DN-M2-VERSIONS-X86.md',
                                                   'RESULTS-DN-M2-VERSIONS-X86-WIT.md'])]),
    ('c-ares whole (cares_whole_j; rows 783-811)', (696, 873), [
        ('SPEC', ['RESULTS-CARES-WHOLE-SPEC.md']),
        ('0A', ['RESULTS-CARES-WHOLE-0A.md']),
        ('L2 S1', ['RESULTS-CARES-WHOLE-S1.md']),
        ('L2 S2', ['RESULTS-CARES-WHOLE-S2-1.md', 'RESULTS-CARES-WHOLE-S2-2.md']),
        ('L2 S3', ['RESULTS-CARES-WHOLE-S3A.md', 'RESULTS-CARES-WHOLE-S3B.md', 'RESULTS-CARES-WHOLE-S3C-1.md',
                   'RESULTS-CARES-WHOLE-S3C-2A.md', 'RESULTS-CARES-WHOLE-S3C-2B.md', 'RESULTS-CARES-WHOLE-S3C-2C.md',
                   'RESULTS-CARES-WHOLE-S3C-2D.md']),
        ('L2 S4', ['RESULTS-CARES-WHOLE-S4A.md', 'RESULTS-CARES-WHOLE-S4C-1.md', 'RESULTS-CARES-WHOLE-S4C-2.md']),
        ('x86 TOP', ['RESULTS-CARES-WHOLE-X86-TOP.md']),
        ('x86 S12', ['RESULTS-CARES-WHOLE-X86-S12.md']),
        ('x86 S3', ['RESULTS-CARES-WHOLE-X86-S3A.md', 'RESULTS-CARES-WHOLE-X86-S3S.md', 'RESULTS-CARES-WHOLE-X86-S3B.md',
                    'RESULTS-CARES-WHOLE-X86-S3C1.md', 'RESULTS-CARES-WHOLE-X86-S3C2A.md', 'RESULTS-CARES-WHOLE-X86-S3C2B.md',
                    'RESULTS-CARES-WHOLE-X86-S3C2B-ARMB.md', 'RESULTS-CARES-WHOLE-X86-S3D.md']),
        ('X1/X2', ['RESULTS-CARES-WHOLE-X86-X1.md', 'RESULTS-CARES-WHOLE-X86-X2.md']),
        ('size + witness', ['RESULTS-CARES-WHOLE-X86-SIZE.md', 'RESULTS-BYTES-BOUND.md', 'RESULTS-CARES-WHOLE-X86-WIT4.md',
                            'RESULTS-CARES-WHOLE-X86-WIT4-RUN.md', 'RESULTS-HEADLINE-WHOLE-GROUND.md']),
        ('main', ['RESULTS-CARES-WHOLE-X86-MAIN.md'])]),
]

ONE = re.compile(r'bf-(\d+)')
RANGE = re.compile(r'bf-(\d+) ?(?:\.\.|…|–| to | through ) ?(?:bf-)?(\d+)')


class Refuse(Exception):
    pass


def cites(text, rng=RANGE):
    out = set(int(n) for n in ONE.findall(text))
    for a, b in rng.findall(text):
        a, b = int(a), int(b)
        if b <= a:
            continue   # `bf-1061-47`-like suffixes and back-references are not ranges
        if b > a + 60:
            raise Refuse('a range bf-%d..%d wider than 60 logs' % (a, b))
        out.update(range(a, b + 1))
    return out


def exists(n):
    return os.path.exists(os.path.join(LOGS, 'bf-%d.log' % n))


def header_module(n):
    with open(os.path.join(LOGS, 'bf-%d.log' % n), encoding='utf-8', errors='replace') as f:
        h = f.readline()
    m = re.search(r'(?:file|targets)=(\S+)', h)
    return m.group(1) if m else '?'


def attribute(span, stages, read, rng=RANGE):
    """[(stage, [logs])], uncited, absent [(n, cited?)]; refuses on a span end its stage does not cite"""
    lo, hi = span
    cited = [(name, set().union(*[cites(read(f), rng) for f in files])) for name, files in stages]
    if lo not in cited[0][1]:
        raise Refuse('span start bf-%d is not cited by the first stage (%s)' % (lo, stages[0][0]))
    if hi not in cited[-1][1]:
        raise Refuse('span end bf-%d is not cited by the last stage (%s)' % (hi, stages[-1][0]))
    owned, uncited, absent = [(name, []) for name, _ in stages], [], []
    for n in range(lo, hi + 1):
        if not exists(n):
            absent.append((n, any(n in cs for _, cs in cited)))
            continue
        for i, (name, cs) in enumerate(cited):
            if n in cs:
                owned[i][1].append(n)
                break
        else:
            uncited.append(n)
    return owned, uncited, absent


def read_file(f):
    return open(os.path.join(ROOT, f), encoding='utf-8').read()


def runs(ns):
    out, i = [], 0
    while i < len(ns):
        j = i
        while j + 1 < len(ns) and ns[j + 1] == ns[j] + 1:
            j += 1
        out.append('%d' % ns[i] if i == j else '%d..%d' % (ns[i], ns[j]))
        i = j + 1
    return ', '.join(out)


def report():
    for title, span, stages in CHAINS:
        owned, uncited, absent = attribute(span, stages, read_file)
        total = sum(len(ns) for _, ns in owned)
        print('== %s: span bf-%d..bf-%d (%d numbers), %d attributed, %d UNCITED, %d ABSENT' % (
            title, span[0], span[1], span[1] - span[0] + 1, total, len(uncited), len(absent)))
        for name, ns in owned:
            print('  %-40s %3d  %s' % (name, len(ns), runs(ns)))
        for n in uncited:
            print('  UNCITED bf-%d  %s' % (n, header_module(n)))
        for n, c in absent:
            print('  ABSENT  bf-%d  (no log; %s)' % (n, 'cited by a chain file' if c else 'cited by no chain file'))
    print('LIMITS: a citation is not a provenance record; a log two stages cite is counted once, at the earlier; spans are')
    print('  declared (ends checked against their stages\' citations); UNCITED logs and ABSENT numbers are counted in no stage;')
    print('  no cost per log is read.')


def selftest():
    fails = []
    title, span, stages = CHAINS[0]
    owned, _, _ = attribute(span, stages, read_file)
    got = {name: len(ns) for name, ns in owned}
    want = {'x86 S12': 3, 'x86 S3': 8, 'X1/X2': 5, 'M C B R G': 13, 'main': 3}
    if {k: got[k] for k in want} != want or sum(want.values()) != 32:
        fails.append('L1: v1.1.2 x86 read %s, PRICE-MUSL-M2-X86 states %s' % ({k: got[k] for k in want}, want))
    # L2: every range form in use reads its whole range (a fixture per form; chain 0's files also cite most range members singly,
    # so a dropped form is invisible there)
    for text in ('bf-10..12', 'bf-10 … bf-12', 'bf-10 to bf-12', 'bf-10–12', 'bf-10…12', 'bf-10 … 12', 'bf-10..bf-12'):
        if cites(text) != {10, 11, 12}:
            fails.append('L2: %r read %s, not {10, 11, 12}' % (text, sorted(cites(text))))
    # L3: a span with a cited number that has no log (bf-99999999 never exists) reads it ABSENT and counts it in no stage
    try:
        o2, u2, a2 = attribute((99999999, 99999999), [('a', ['x'])], lambda f: 'bf-99999999')
        if a2 != [(99999999, True)] or any(ns for _, ns in o2):
            fails.append('L3: a cited number with no log read owned %s absent %s' % (o2, a2))
    except Exception as e:   # a crash is not a reading
        fails.append('L3: a cited number with no log crashed the tool (%s: %s)' % (type(e).__name__, e))
    o, u, _ = attribute((941, 942), [('a', ['x']), ('b', ['y'])], lambda f: {'x': 'bf-941 bf-942', 'y': 'bf-941 bf-942'}[f])
    if [len(ns) for _, ns in o] != [2, 0]:
        fails.append('L4: a log cited at two stages was not counted once, at the earlier (%s)' % o)
    for f in fails:
        print('SELFTEST FAIL', f)
    print('SELFTEST %s: %d of 4 arms' % ('PASS' if not fails else 'FAIL', 4 - len({f.split(':')[0] for f in fails})))
    return 0 if not fails else 1


def main(argv):
    if argv[1:2] == ['--selftest']:
        return selftest()
    report()
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except Refuse as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
