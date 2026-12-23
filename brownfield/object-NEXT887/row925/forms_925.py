#!/usr/bin/env python3
"""forms_925.py — STATUS-vir row 925 (PREDICTIONS-CHAIN-FORMS-925): a CENSUS, over every declared chain's files, of two citation
forms tools/chain_logs.py does not read and two shapes it reads as ownership, and of what each would move if it were read.
tools/chain_logs.py is imported and NEVER changed: every reading below is the tool's own rule (its `cites`, its span check, its
earliest-stage order, its `report`) over pieces of the same files.

usage (from brownfield/): python3 -I -B object-NEXT887/row925/forms_925.py [--chains K] [--selftest | --mutant M1|M2]
  --chains K (row 926): read the first K declared chains only; run_925.sh passes 26, the chains this census was written over.

THE FORMS (an extra citation the tool does not read today):
- COMMA: a list of bare numbers after ONE `bf-` prefix: `bf-213, 215, 216, 220–222 and 241`. An item is PLAUSIBLE iff no word
  follows it (`bf-213, 3 errors` is not a list) and each of its numbers lies within 60 of the prefix's (the tool's own run width).
- SLASH: `bf-219/223`, `bf-219/223/228`. An item is PLAUSIBLE iff it lies within 60 of the prefix's number.
THE SHAPES (a citation the tool reads, here read as CONTEXT, tier 2):
- NEXT: a `**Next…` label (from the label to the line's end), a line opening `Next:`, or a section under a `# Next` heading.
- ADD: a section under a heading naming an addendum (`Addendum`, `ADDENDUM`, `Add. N`) to the next heading of its level or
  higher; a paragraph opening `**Addendum`/`**Add.`; an inline `*(Addendum …)*` note.
A TIERED reading gives a log to the earliest stage citing it in a tier-1 piece; only a log no tier-1 piece cites goes to the
earliest stage citing it at tier 2. So a tiered reading never changes a chain's totals, only its stage figures.

READINGS: R0 (the tool) · R1 COMMA · R2 SLASH · R3 NEXT tiered · R4 ADD tiered · R34 both shapes · RALL all four.
LIMITS (printed): only `bf-`-anchored shapes are read (a log named without its prefix, or only in a Lean comment, is invisible);
the PLAUSIBLE class is mechanical and is read by hand on the page; a move's citing lines are printed for that reading, and the
census does not decide which reading is right.
"""
import contextlib
import io
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(BF, 'tools'))
sys.dont_write_bytecode = True
import chain_logs as C  # noqa: E402

TOOL_ATTRIBUTE = C.attribute
HEAD = re.compile(r'bf-(\d+)(?: ?(?:\.\.|…|–| to | through ) ?(?:bf-)?\d+)?')
ITEM = re.compile(r'(?:\s*,\s*(?:and\s+)?|\s+and\s+)(?!bf-)(\d+)(?:\s?(?:\.\.|…|–|-)\s?(\d+))?')
SLASH_ITEM = re.compile(r'/(?!bf-)(\d+)')
WORD_AFTER = re.compile(r'\s*(?!and\b)[A-Za-z%]')
HEADING = re.compile(r'(#{1,6})\s')
ADD_WORDS = re.compile(r'\b(?:Addendum|ADDENDUM)\b|\bAdd\.\s*\d')
NEXT_HEAD = re.compile(r'#{1,6}\s+(?:\*\*)?(?:Next|NEXT)\b')
BOLD_ADD = re.compile(r'\s*(?:[-*]\s+)?\*\*(?:Addendum|ADDENDUM|Add\.)')
INLINE_ADD = re.compile(r'\*\((?:Addendum|ADDENDUM|Add\.)[^*]*?\)\*')
NEXT_LABEL = re.compile(r'\*\*(?:Next|NEXT)\b|^\s*(?:[-*]\s+)?(?:Next|NEXT)\s*:')
READINGS = {'R0': (), 'R1': ('comma',), 'R2': ('slash',), 'R3': ('next',), 'R4': ('add',), 'R34': ('next', 'add'),
            'RALL': ('comma', 'slash', 'next', 'add')}
MUTANT = None


def comma_items(text):
    """[(prefix N, (a, b), plausible?, why)] for every bare item of a comma list after one `bf-` prefix"""
    out = []
    for h in HEAD.finditer(text):
        n, e = int(h.group(1)), h.end()
        while True:
            m = ITEM.match(text, e)
            if not m:
                break
            a = int(m.group(1))
            b = int(m.group(2)) if m.group(2) else a
            why = []
            if WORD_AFTER.match(text, m.end()):
                why.append('word')
            if b < a or b > a + 60 or abs(a - n) > 60 or abs(b - n) > 60:
                why.append('distance')
            out.append((n, (a, b), not why, ','.join(why)))
            e = m.end()
    return [] if MUTANT == 'M1' else out


def slash_items(text):
    out = []
    for h in re.finditer(r'bf-(\d+)', text):
        n, e = int(h.group(1)), h.end()
        while True:
            m = SLASH_ITEM.match(text, e)
            if not m:
                break
            a = int(m.group(1))
            ok = abs(a - n) <= 60
            out.append((n, (a, a), ok, '' if ok else 'distance'))
            e = m.end()
    return out


def pieces(text):
    """[(lineno, kind, piece)] with kind body · next-label · next-section · add-section · add-bold · add-inline"""
    out, section, para = [], None, False
    for i, line in enumerate(text.split('\n'), 1):
        h = HEADING.match(line)
        if h:
            lv = len(h.group(1))
            if section and lv <= section[1]:
                section = None
            if not section:
                if ADD_WORDS.search(line):
                    section = ('add-section', lv)
                elif NEXT_HEAD.match(line):
                    section = ('next-section', lv)
            para = False
        if section:
            out.append((i, section[0], line))
            continue
        if not line.strip():
            para = False
        elif not para and BOLD_ADD.match(line):
            para = True
        if para:
            out.append((i, 'add-bold', line))
            continue
        spans = [(m.start(), m.end(), 'add-inline') for m in INLINE_ADD.finditer(line)]
        nl = NEXT_LABEL.search(line)
        if nl and not any(s <= nl.start() < e for s, e, _ in spans):
            spans = [s for s in spans if s[1] <= nl.start()] + [(nl.start(), len(line), 'next-label')]
        pos = 0
        for s, e, k in sorted(spans):
            if s > pos:
                out.append((i, 'body', line[pos:s]))
            out.append((i, k, line[s:e]))
            pos = e
        if pos < len(line) or not spans:
            out.append((i, 'body', line[pos:]))
    return out


def piece_cites(piece, forms):
    out = set(C.cites(piece))
    if 'comma' in forms:
        for _, (a, b), ok, _ in comma_items(piece):
            if ok:
                out.update(range(a, b + 1))
    if 'slash' in forms:
        for _, (a, b), ok, _ in slash_items(piece):
            if ok:
                out.update(range(a, b + 1))
    return out


def tier(kind, forms):
    if MUTANT == 'M2':
        return 1
    if kind.startswith('next') and 'next' in forms:
        return 2
    if kind.startswith('add') and 'add' in forms:
        return 2
    return 1


_cache = {}


def file_cites(f, forms, read=None):
    """{n: [(lineno, tier)]} for one file under a reading"""
    key = (f, forms, read)
    if key not in _cache:
        d = {}
        for i, kind, p in pieces((read or C.read_file)(f)):
            t = tier(kind, forms)
            for n in piece_cites(p, forms):
                d.setdefault(n, []).append((i, t))
        _cache[key] = d
    return _cache[key]


def attribute_r(span, stages, forms, read=None):
    """the tool's attribute, tiered: (owned, uncited, absent, where) — where[n] = (stage index, tier) of the owner"""
    lo, hi = span
    per = []
    for name, files in stages:
        t1, t2 = set(), set()
        for f in files:
            for n, ws in file_cites(f, forms, read).items():
                (t1 if any(t == 1 for _, t in ws) else t2).add(n)
        per.append((name, t1, t2 - t1))
    if lo not in per[0][1] | per[0][2]:
        raise C.Refuse('span start bf-%d is not cited by the first stage (%s)' % (lo, stages[0][0]))
    if hi not in per[-1][1] | per[-1][2]:
        raise C.Refuse('span end bf-%d is not cited by the last stage (%s)' % (hi, stages[-1][0]))
    owned, uncited, absent, where = [(name, []) for name, _ in stages], [], [], {}
    for n in range(lo, hi + 1):
        if not C.exists(n):
            absent.append((n, any(n in a | b for _, a, b in per)))
            continue
        hit = next(((i, 1) for i, (_, a, _) in enumerate(per) if n in a), None) or \
            next(((i, 2) for i, (_, _, b) in enumerate(per) if n in b), None)
        if hit is None:
            uncited.append(n)
        else:
            owned[hit[0]][1].append(n)
            where[n] = hit
    return owned, uncited, absent, where


def report_under(forms, k):
    """chain_logs.report(k)'s exact text with the tool's attribute replaced by the tiered one (the module is not edited)"""
    C.attribute = lambda span, stages, read, rng=C.RANGE: attribute_r(span, stages, forms)[:3]
    try:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            C.report(k)
        return buf.getvalue()
    finally:
        C.attribute = TOOL_ATTRIBUTE


def chain_files():
    return sorted(set(f for _, _, st in C.CHAINS for _, fs in st for f in fs))


def cite_lines(f, n, forms):
    return ['%s:%d%s' % (f, i, '' if t == 1 else '(t2)') for i, t in file_cites(f, forms).get(n, [])]


STORED = [('price916/chain-logs.out', 'run_916'), ('row918/chain-logs-918.out', 'run_918'),
          ('row920/chain-logs-920.out', 'run_920'), ('row921/chain-logs-921.out', 'run_921'),
          ('row922/chain-logs-922.out', 'run_922'), ('row923/chain-logs-923.out', 'run_923'),
          ('row924/chain-logs-924.out', 'run_924'), ('price917/chain-logs.out', 'no run script')]


def stored_runs():
    out = []
    for rel, who in STORED:
        p = os.path.join(BF, 'object-NEXT887', rel)
        s = open(p, encoding='utf-8').read()
        out.append((rel, who, sum(1 for x in s.split('\n') if x.startswith('== ')), s))
    return out


def census():
    files = chain_files()
    print('forms_925: %d chains, %d distinct chain files, %d lines' % (
        len(C.CHAINS), len(files), sum(C.read_file(f).count('\n') + 1 for f in files)))

    print('\n## A. THE FORMS, every instance in a chain file (item: PLAUSIBLE, or REJECTED with its reason)')
    for form, fn in (('COMMA', comma_items), ('SLASH', slash_items)):
        lines, items, plaus = 0, 0, 0
        for f in files:
            for i, line in enumerate(C.read_file(f).split('\n'), 1):
                its = fn(line)
                if not its:
                    continue
                lines += 1
                items += len(its)
                plaus += sum(1 for it in its if it[2])
                cells = ' '.join('%s%s' % ('%d' % a if a == b else '%d..%d' % (a, b), '' if ok else '[REJ:%s]' % why)
                                 for _, (a, b), ok, why in its)
                print('  %s %s:%d  prefix bf-%d  items %s' % (form, f, i, its[0][0], cells))
                print('      | %s' % line.strip()[:150])
        print('  %s TOTAL: %d lines, %d items, %d PLAUSIBLE, %d REJECTED' % (form, lines, items, plaus, items - plaus))

    print('\n## B. THE SHAPES, every tier-2 piece that cites a log (by kind)')
    kinds = {}
    for f in files:
        for i, kind, p in pieces(C.read_file(f)):
            if kind == 'body':
                continue
            ns = C.cites(p)
            k = kinds.setdefault(kind, [0, 0, set()])
            k[0] += 1
            k[2].add(f)
            if ns:
                k[1] += 1
                if kind.startswith('next'):
                    print('  %s %s:%d cites %s | %s' % (kind, f, i, C.runs(sorted(ns)), p.strip()[:120]))
    for kind in sorted(kinds):
        print('  %-13s pieces %4d, citing %4d, files %3d' % (kind, kinds[kind][0], kinds[kind][1], len(kinds[kind][2])))
    print('  (add-* pieces citing a log are listed only where a reading MOVES one: section C)')

    print('\n## B2. THE WORDS the shapes are named by, OUTSIDE the detected pieces (a second axis: the word, not the shape)')
    for word, pat, pre in (('next', re.compile(r'(?i)\bnext\b'), 'next'), ('addend', re.compile(r'(?i)addend|\badd\.\s*\d'), 'add')):
        hits = []
        for f in files:
            for i, kind, p in pieces(C.read_file(f)):
                if kind == 'body' and pat.search(p) and C.cites(p):
                    hits.append((f, i, p))
        print('  %r in a body piece that cites a log: %d' % (word, len(hits)))
        for f, i, p in hits:
            print('    %s:%d | %s' % (f, i, p.strip()[:140]))

    print('\n## C. EACH READING AGAINST R0 (the tool), chain by chain: totals, stage figures, every moved log')
    base = {}
    for title, span, stages in C.CHAINS:
        base[title] = attribute_r(span, stages, ())
    for rname, forms in READINGS.items():
        if not forms:
            continue
        print('-- %s %s' % (rname, '+'.join(forms)))
        moved_chains, t2_total = 0, [0]
        for title, span, stages in C.CHAINS:
            o0, u0, a0, w0 = base[title]
            try:
                o, u, a, w = attribute_r(span, stages, forms)
            except C.Refuse as e:
                print('  %s: REFUSED (%s)' % (title, e))
                moved_chains += 1
                continue
            fig0 = [len(ns) for _, ns in o0]
            fig = [len(ns) for _, ns in o]
            t2only = sorted(n for n in w if w[n][1] == 2)
            if t2only:
                t2_total[0] += len(t2only)
                print('  T2-ONLY %s: %s (owned by a tier-2 piece alone; dropping tier 2 would make each UNCITED)' % (
                    title.split(' (')[0], C.runs(t2only)))
            if fig0 == fig and u0 == u and a0 == a and all(w0.get(n, (None,))[0] == w[n][0] for n in w):
                continue
            moved_chains += 1
            print('  %s' % title)
            print('    totals %d/%d/%d -> %d/%d/%d (attributed/UNCITED/ABSENT)' % (
                sum(fig0), len(u0), len(a0), sum(fig), len(u), len(a)))
            print('    stages %s -> %s' % ('·'.join(map(str, fig0)), '·'.join(map(str, fig))))
            for n in sorted(set(w0) | set(w) | set(u0) | set(u)):
                s0 = stages[w0[n][0]][0] if n in w0 else 'UNCITED'
                s1 = stages[w[n][0]][0] if n in w else 'UNCITED'
                if s0 == s1:
                    continue
                t2 = n in w and w[n][1] == 2
                print('    bf-%d: %s -> %s%s' % (n, s0, s1, '  (tier 2 only: no tier-1 piece cites it)' if t2 else ''))
                for si in sorted(set(x[0] for x in (w0.get(n), w.get(n)) if x)):
                    for f in stages[si][1]:
                        cl = cite_lines(f, n, forms)
                        if cl:
                            print('      %s' % ' '.join(cl))
        print('  %s: %d of %d chains move; %d logs T2-ONLY' % (rname, moved_chains, len(C.CHAINS), t2_total[0]))

    print('\n## D. THE STORED RUNS under each reading (its own K; SAME = byte-identical to the stored file)')
    for rel, who, k, s in stored_runs():
        cells = []
        for rname, forms in READINGS.items():
            got = report_under(forms, k)
            if got == s:
                cells.append('%s SAME' % rname)
            else:
                d = sum(1 for x, y in zip(got.split('\n'), s.split('\n')) if x != y) + abs(got.count('\n') - s.count('\n'))
                cells.append('%s MOVES(%d lines)' % (rname, d))
        print('  %-28s %-14s K=%2d  %s' % (rel, who, k, ' · '.join(cells)))
    print('LIMITS: only `bf-`-anchored shapes are read (a number without its prefix, or in a Lean comment, is invisible); the')
    print('  PLAUSIBLE class is mechanical and is read by hand on the page; a tiered reading never changes a chain\'s totals; the')
    print('  census prints the citing lines of every move and does not decide which reading is right.')


def selftest():
    fails = []
    # S1 the forms, one fixture each (SRC-A:15's list as row 923 quoted it), and a word after a bare number is not a list
    src_a = 'bf-213, 215, 216, 218, 220–222, 224–227, 229–231 and 241'
    want = {213, 215, 216, 218, 220, 221, 222, 224, 225, 226, 227, 229, 230, 231, 241}
    if piece_cites(src_a, ('comma',)) != want or piece_cites(src_a, ()) != {213}:
        fails.append('S1: the comma list read %s (R1) / %s (R0)' % (sorted(piece_cites(src_a, ('comma',))),
                                                                     sorted(piece_cites(src_a, ()))))
    if piece_cites('bf-213, 3 errors at :77', ('comma',)) != {213}:
        fails.append('S1: `bf-213, 3 errors` read %s' % sorted(piece_cites('bf-213, 3 errors at :77', ('comma',))))
    if piece_cites("bf-219/223/228's profiles", ('slash',)) != {219, 223, 228}:
        fails.append('S1: the slash read %s' % sorted(piece_cites("bf-219/223/228's profiles", ('slash',))))
    # S2 the pieces lose nothing: per file, the union of its pieces' citations equals the tool's own read of the whole text;
    # and R0 equals the tool's attribute on every declared chain
    for f in chain_files():
        u = set()
        for _, _, p in pieces(C.read_file(f)):
            u |= C.cites(p)
        if u != C.cites(C.read_file(f)):
            fails.append('S2: %s pieces cite %d, the whole text %d' % (f, len(u), len(C.cites(C.read_file(f)))))
    for title, span, stages in C.CHAINS:
        if attribute_r(span, stages, ())[:3] != TOOL_ATTRIBUTE(span, stages, C.read_file):
            fails.append('S2: R0 differs from the tool on %s' % title)
    # S3 R0's report is each stored run, byte for byte (the seven run_9xx outputs)
    for rel, who, k, s in stored_runs():
        if who.startswith('run_') and report_under((), k) != s:
            fails.append('S3: R0 does not reproduce %s (K=%d)' % (rel, k))
    # S4 a plant: an earlier stage's addendum cites the log a later stage's body cites; tiered, the later stage owns it
    texts = {'x': 'bf-10 bf-11\n\n## Addendum 1 (found at bf-12)\nbf-12 fixed it\n', 'y': 'bf-12 bf-13\n**Next:** bf-14\n',
             'z': 'bf-14\n'}
    st = [('a', ['x']), ('b', ['y']), ('c', ['z'])]
    rd = texts.get
    saved = C.exists
    C.exists = lambda n: True
    try:
        f0 = [len(ns) for _, ns in attribute_r((10, 14), st, (), rd)[0]]
        f4 = [len(ns) for _, ns in attribute_r((10, 14), st, ('add',), rd)[0]]
        f3 = [len(ns) for _, ns in attribute_r((10, 14), st, ('next',), rd)[0]]
    finally:
        C.exists = saved
    if (f0, f4, f3) != ([3, 2, 0], [2, 3, 0], [3, 1, 1]):
        fails.append('S4: the plant read R0 %s, R4 %s, R3 %s, not [3,2,0] [2,3,0] [3,1,1]' % (f0, f4, f3))
    for f in fails:
        print('SELFTEST FAIL', f)
    print('SELFTEST %s: %d of 4 arms' % ('PASS' if not fails else 'FAIL', 4 - len({f.split(':')[0] for f in fails})))
    return 0 if not fails else 1


def pin_chains(argv):
    """(row 926, PREDICTIONS-CHAIN-LOGS-926) a leading `--chains K` truncates C.CHAINS to its first K before anything reads it,
    so a run stored at K (run_925.sh passes 26) reproduces after later chains are declared; absent, every declared chain is
    read, as at row 925. Returns argv without the two words."""
    if argv[1:2] != ['--chains']:
        return argv
    if len(argv) < 3 or not argv[2].isdigit() or not 1 <= int(argv[2]) <= len(C.CHAINS):
        print('forms_925: --chains takes one K in 1..%d' % len(C.CHAINS))
        sys.exit(2)
    del C.CHAINS[int(argv[2]):]
    return argv[:1] + argv[3:]


def main(argv):
    global MUTANT
    argv = pin_chains(argv)
    if argv[1:2] == ['--selftest']:
        return selftest()
    if argv[1:2] == ['--mutant'] and len(argv) == 3 and argv[2] in ('M1', 'M2'):
        MUTANT = argv[2]
        print('MUTANT %s (%s)' % (MUTANT, {'M1': 'comma items dropped', 'M2': 'every piece tier 1'}[MUTANT]))
        rc = selftest()
        print('MUTANT %s: %s' % (MUTANT, 'RED (rc %d)' % rc if rc else 'GREEN: the arms cannot see it'))
        return 0 if rc else 1
    census()
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
