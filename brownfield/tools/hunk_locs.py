#!/usr/bin/env python3
"""hunk_locs.py — STATUS-vir row 757, second half: each upstream diff hunk of the two fix packets mapped MECHANICALLY to the
translated term's debug locations: upstream line -> extraction file line -> the .ll's `!DILocation`s -> T's blocks.

usage: python3 -I tools/hunk_locs.py [--out FILE | --check FILE]   (run from brownfield/; default writes packets/HUNK-LOCS.md, 'x')
       python3 -I tools/hunk_locs.py --selftest

The chain, each link checked or refused (rc 1):
  0. the committed packet diff is REGENERATED from the two frozen upstream blobs (`diff -u --label a/F --label b/F`, F read from
     the diff's own `---` line) and must equal the committed bytes; every hunk header's counts must equal its lines;
  1. upstream line -> extraction line: difflib's alignment of the upstream blob with the extraction file (exact line text); a
     line is MAPPED only inside an equal run of >= 3 lines, or of lines each >= 8 characters stripped (so a lone `}` or blank line
     never maps by accident). A line the extraction changed (a stated deviation) or did not take is printed UNMAPPED, never
     guessed;
  2. extraction line -> `!DILocation`: the .ll's `!DIFile` for the extraction's basename must carry the MD5 of the extraction file
     on disk (so the .ll was compiled from exactly these bytes and its line numbers are this file's);
  3. `!DILocation` -> T's blocks: T's OWN parser (tools/llvm2s1.py `parse`) reads the .ll; a block's tag is its label's index, as
     T's dispatcher numbers it (`tag = {l: i for i, l in enumerate(labels)}`), so the tag is independent of T's flags.
Output: per hunk, every line (context ' ', removed '-', added '+') with its upstream line, extraction line and T blocks, and a
summary of the CHANGED lines: how many map, and to which blocks.
LIMITS (printed with the output): a line maps by its text, so a verbatim line the extraction moved maps where it now is; a
deviated line is unmapped even when its block is obvious to a reader; blocks are T's dispatcher blocks (instructions with no
`!dbg` carry no line); the hunks the proofs do not model are mapped as far as the extractions reach, which is the point."""
import difflib
import hashlib
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import llvm2s1  # noqa: E402  (T's own parser, never a copy)

OUT = os.path.join('packets', 'HUNK-LOCS.md')
PAIRS = [
    ('c-ares CVE-2016-5180', 'packets/cares-CVE-2016-5180.diff',
     ('object-CARES/ares_create_query.c.cares-1_11_0.upstream',
      [('object-CARES/cares_count.c', 'object-CARES/cares_count.O0.ll'),
       ('object-CARES/cares_encode.c', 'object-CARES/cares_encode.O0.ll')]),
     ('object-CARES/ares_create_query.c.cares-1_12_0.upstream',
      [('object-CARES/cares_size_fixed.c', 'object-CARES/cares_size_fixed.O0.ll'),
       ('object-CARES/cares_encode_fixed.c', 'object-CARES/cares_encode_fixed.O0.ll')])),
    ('c-ares CVE-2016-5180, the AGENT-WRITTEN fix A1 (row 762; DESIGN-CARES-AGENT-FIX)', 'packets/cares-CVE-2016-5180-agentA1.diff',
     ('object-CARES/ares_create_query.c.cares-1_11_0.upstream',
      [('object-CARES/cares_count.c', 'object-CARES/cares_count.O0.ll')]),
     ('object-CARES/ares_create_query.c.cares-1_11_0.agentA1',
      [('object-CARES/cares_count_a1.c', 'object-CARES/cares_count_a1.O0.ll')])),
    ('sudo CVE-2021-3156', 'packets/sudo-CVE-2021-3156.diff',
     ('object-SUDO/sudoers.c.SUDO_1_9_5p1.upstream',
      [('object-SUDO/unescape_packed.c', 'object-SUDO/unescape_packed.O0.ll')]),
     ('object-SUDO/sudoers.c.SUDO_1_9_5p2.upstream',
      [('object-SUDO/unescape_packed_fixed.c', 'object-SUDO/unescape_packed_fixed.O0.ll')])),
    ('sudo CVE-2021-3156, the AGENT-WRITTEN fix B1 (row 766; DESIGN-SUDO-AGENT-FIX)', 'packets/sudo-CVE-2021-3156-agentB1.diff',
     ('object-SUDO/sudoers.c.SUDO_1_9_5p1.upstream',
      [('object-SUDO/unescape_packed.c', 'object-SUDO/unescape_packed.O0.ll')]),
     ('object-SUDO/sudoers.c.SUDO_1_9_5p1.agentB1',
      [('object-SUDO/unescape_packed_b1.c', 'object-SUDO/unescape_packed_b1.O0.ll')])),
    # row 863: musl's packet (row 859, which had no map) and the AGENT-WRITTEN fix M2's, appended so every earlier section's
    # bytes are unchanged
    ('musl CVE-2014-3484', 'packets/musl-CVE-2014-3484.diff',
     ('object-MUSL/dn_expand.c.v1.1.1.upstream', [('object-MUSL/dn_expand.c', 'object-MUSL/dn_expand.O0.ll')]),
     ('object-MUSL/dn_expand.c.v1.1.2.upstream', [('object-MUSL/dn_expand_fixed.c', 'object-MUSL/dn_expand_fixed.O0.ll')])),
    ('musl CVE-2014-3484, the AGENT-WRITTEN fix M2 (row 863; DESIGN-MUSL-AGENT-FIX)', 'packets/musl-CVE-2014-3484-agentM2.diff',
     ('object-MUSL/dn_expand.c.v1.1.1.upstream', [('object-MUSL/dn_expand.c', 'object-MUSL/dn_expand.O0.ll')]),
     ('object-MUSL/dn_expand.c.v1.1.1.agentM2', [('object-MUSL/dn_expand_m2.c', 'object-MUSL/dn_expand_m2.O0.ll')])),
]


class Refused(Exception):
    pass


def rd(p):
    return open(p, 'rb').read()


# ---------------------------------------------------------------------------------------------------------- 0. the diff
HUNK = re.compile(r'^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@')


def parse_diff(text):
    lines = text.split('\n')
    if not (lines[0].startswith('--- ') and lines[1].startswith('+++ ')):
        raise Refused('the diff does not open with ---/+++')
    hunks, k = [], 2
    while k < len(lines):
        m = HUNK.match(lines[k])
        if not m:
            if lines[k] == '' and k == len(lines) - 1:
                break
            raise Refused('diff line %d is not a hunk header: %r' % (k + 1, lines[k][:40]))
        a, b, c, d = int(m.group(1)), int(m.group(2) or 1), int(m.group(3)), int(m.group(4) or 1)
        body, o, n = [], a, c
        k += 1
        while k < len(lines) and lines[k][:1] in (' ', '-', '+', '\\'):
            t, s = lines[k][0], lines[k][1:]
            if t == ' ':
                body.append((' ', o, n, s)); o += 1; n += 1
            elif t == '-':
                body.append(('-', o, None, s)); o += 1
            elif t == '+':
                body.append(('+', None, n, s)); n += 1
            k += 1
        if o - a != b or n - c != d:
            raise Refused('hunk @@ -%d,%d +%d,%d @@ holds %d old and %d new lines' % (a, b, c, d, o - a, n - c))
        hunks.append(((a, b, c, d), body))
    return lines[0][4:], hunks


def regenerate(old, new, label):
    f = label[2:] if label.startswith('a/') else label
    r = subprocess.run(['diff', '-u', '--label', 'a/' + f, '--label', 'b/' + f, old, new], capture_output=True)
    if r.returncode not in (0, 1):
        raise Refused('diff rc %d' % r.returncode)
    return r.stdout


# ---------------------------------------------------------------------------------------------------------- 1. upstream -> extraction
def align(up_lines, ex_lines):
    """{upstream line (1-based): extraction line (1-based)} over the accepted equal runs."""
    m = {}
    sm = difflib.SequenceMatcher(a=up_lines, b=ex_lines, autojunk=False)
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag != 'equal':
            continue
        run = up_lines[i1:i2]
        if i2 - i1 >= 3 or all(len(x.strip()) >= 8 for x in run):
            for t in range(i2 - i1):
                m[i1 + t + 1] = j1 + t + 1
    return m


# ---------------------------------------------------------------------------------------------------------- 2+3. extraction -> blocks
def blocks_by_line(c_path, c_bytes, ll_text):
    base = os.path.basename(c_path)
    fl = re.findall(r'!DIFile\(filename: "([^"]*)", directory: "[^"]*", checksumkind: CSK_MD5, checksum: "([0-9a-f]{32})"\)',
                    ll_text)
    mine = [ck for fn, ck in fl if fn == base]
    if len(mine) != 1:
        raise Refused('%d !DIFile entries named %s in its .ll' % (len(mine), base))
    if mine[0] != hashlib.md5(c_bytes).hexdigest():
        raise Refused('%s: the .ll was compiled from other bytes (MD5 %s, the file on disk %s)' % (
            base, mine[0], hashlib.md5(c_bytes).hexdigest()))
    fname, _, _, blocks, locs = llvm2s1.parse(ll_text)
    by = {}
    for tag, (lab, ins) in enumerate(blocks):
        for _, dbg in ins:
            if dbg in locs:
                by.setdefault(locs[dbg][0], set()).add((tag, lab))
    return fname, by


# ---------------------------------------------------------------------------------------------------------- the map
def map_pair(diff_path, old, new, files=None):
    """files: {path: bytes} overrides (the selftest's plants); everything else is read from disk."""
    get = (lambda p: files[p] if files and p in files else rd(p))
    text = get(diff_path).decode('utf-8')
    label, hunks = parse_diff(text)
    if not files or diff_path not in files or files.get('__regen__', True):
        regen = regenerate(old[0], new[0], label)
        if regen != get(diff_path):
            raise Refused('%s is not the regenerated upstream diff' % diff_path)
    sides = {}
    for side, (up, exs) in (('old', old), ('new', new)):
        up_lines = get(up).decode('utf-8').split('\n')
        sides[side] = []
        for c, ll in exs:
            cb = get(c)
            fname, by = blocks_by_line(c, cb, get(ll).decode('utf-8'))
            sides[side].append((c, fname, align(up_lines, cb.decode('utf-8').split('\n')), by))
    out = []
    for (a, b, c_, d), body in hunks:
        rows = []
        for t, o, n, s in body:
            hits = []
            for side, ln in (('old', o), ('new', n)):
                if ln is None:
                    continue
                for cpath, fname, m, by in sides[side]:
                    if ln in m:
                        hits.append((side, cpath, m[ln], fname, sorted(by.get(m[ln], set()))))
            rows.append((t, o, n, s, hits))
        out.append(((a, b, c_, d), rows))
    return label, out


def esc(s):
    return s.replace('|', '\\|').replace('`', "'").replace('\t', '    ')   # a code span keeps `\` literal; a table needs `\|`


def render():
    lines = ['# HUNK-LOCS — each fix-packet hunk at the translated term\'s debug locations (STATUS-vir row 757, second half)', '',
             'GENERATED by `python3 -I tools/hunk_locs.py` (run from brownfield/); do not edit, regenerate. The chain and its checks are',
             'the tool\'s docstring: the diff regenerated from the frozen upstream blobs; upstream line -> extraction line by exact text',
             '(equal runs of >= 3 lines, or of lines each >= 8 characters); each extraction file is the one its .ll was compiled from',
             '(the `!DIFile` MD5); T\'s blocks by T\'s own `parse` (tag = the label\'s index in T\'s dispatcher).', '',
             'LIMITS: a line maps by its text; a deviated line is UNMAPPED (—) even where its block is plain to a reader; instructions with',
             'no `!dbg` carry no line; hunks the proofs do not model are mapped as far as the extractions reach.', '']
    for name, diff, old, new in PAIRS:
        label, hunks = map_pair(diff, old, new)
        lines += ['## %s (%s; %d hunk%s)' % (name, diff, len(hunks), '' if len(hunks) == 1 else 's'), '']
        lines += ['Extractions: old side %s; new side %s.' % (', '.join(c for c, _ in old[1]), ', '.join(c for c, _ in new[1])), '']
        for k, ((a, b, c, d), rows) in enumerate(hunks, 1):
            ch = [r for r in rows if r[0] != ' ']
            chm = [r for r in ch if r[4]]
            touched = {}
            for r in chm:
                for side, cpath, el, fname, bl in r[4]:   # keyed by the EXTRACTION FILE: sudo's p1 and p2 both define
                    for tag, lab in bl:                    # `unescape_packed`, so a function name does not say which term
                        touched.setdefault((side, '%s (%s)' % (os.path.basename(cpath), fname)), set()).add('%d %s' % (tag, lab))
            lines += ['### hunk %d of %d: `@@ -%d,%d +%d,%d @@`' % (k, len(hunks), a, b, c, d), '']
            summ = '; '.join('%s `%s` blocks %s' % (side, fname, ', '.join(sorted(v, key=lambda x: int(x.split()[0]))))
                             for (side, fname), v in sorted(touched.items()))
            lines += ['**Changed lines: %d (%d removed, %d added); mapped %d, UNMAPPED %d.** %s' % (
                len(ch), sum(1 for r in ch if r[0] == '-'), sum(1 for r in ch if r[0] == '+'), len(chm), len(ch) - len(chm),
                ('T blocks reached by the changed lines: ' + summ + '.') if summ else 'No changed line reaches a T block.'), '']
            lines += ['| | old | new | upstream text | extraction:line | T blocks (tag label) |', '|---|---|---|---|---|---|']
            for t, o, n, s, hits in rows:
                ex = '<br>'.join('%s:%d' % (os.path.basename(cp), el) for _, cp, el, _, _ in hits) or '—'
                bl = '<br>'.join(', '.join('%d %s' % x for x in b_) or '(no located instruction)' for _, _, _, _, b_ in hits) or '—'
                lines.append('| %s | %s | %s | `%s` | %s | %s |' % (t if t != ' ' else '·', o or '', n or '', esc(s.strip()) or ' ',
                                                                   ex, bl))
            lines.append('')
    return '\n'.join(lines) + '\n'


# ---------------------------------------------------------------------------------------------------------- the selftest
def selftest():
    name, diff, old, new = PAIRS[0]
    up = rd(old[0]).decode('utf-8').split('\n')
    vul = [i + 1 for i, l in enumerate(up) if l.strip() == "if (*name && *(p - 1) != '.')"]
    passed, arms = 0, 0

    def arm(label, ok):
        nonlocal passed, arms
        arms += 1
        passed += bool(ok)
        print('  %s %s' % ('PASS' if ok else 'FAIL', label))

    def blocks_of(files, line, side='old', cfile='object-CARES/cares_count.c'):
        _, hunks = map_pair(diff, old, new, files)
        for _, rows in hunks:
            for t, o, n, s, hits in rows:
                if (o if side == 'old' else n) == line:
                    return [b_ for sd, cp, _, _, b_ in hits if cp == cfile]
        return None

    arm('A0 the vulnerable count line occurs once in 1.11.0 (%s)' % vul, len(vul) == 1)
    green = blocks_of(None, vul[0])
    arm('A1 GREEN: it maps into cares_count.c and reaches T blocks %s' % green, bool(green) and bool(green[0]))
    c = 'object-CARES/cares_count.c'
    cb = rd(c)
    pert = cb.replace(b"if (*name && *(p - 1) != '.')", b"if (*name && *(p - 1) != '.') ", 1)
    try:
        blocks_of({c: pert, '__regen__': True}, vul[0])
        arm('A2 RED: a perturbed extraction line is refused (MD5) before it can map', False)
    except Refused as e:
        arm('A2 RED: a perturbed extraction line is refused (%s)' % str(e)[:60], 'MD5' in str(e))
    # A3: the text axis alone: align() with the perturbed line drops it
    m = align(up, pert.decode('utf-8').split('\n'))
    arm('A3 RED: align() maps the line at its text (%s) and not once perturbed (%s)' % (
        vul[0] in align(up, cb.decode('utf-8').split('\n')), vul[0] in m), vul[0] not in m and vul[0] in align(up, cb.decode('utf-8').split('\n')))
    ll = 'object-CARES/cares_count.O0.ll'
    llt = rd(ll).decode('utf-8')
    shifted = re.sub(r'(!DILocation\(line: )(\d+)', lambda mm: mm.group(1) + str(int(mm.group(2)) + 1000), llt)
    sh = blocks_of({ll: shifted.encode('utf-8'), '__regen__': True}, vul[0])
    arm('A4 RED: DILocation lines shifted by 1000 leave the line with no located instruction (%s)' % sh, sh == [[]])
    dt = rd(diff)
    bad = dt.replace(b'@@ -85,57 +85,31 @@', b'@@ -85,58 +85,31 @@', 1)
    try:
        map_pair(diff, old, new, {diff: bad, '__regen__': False})
        arm('A5 RED: a hunk header whose counts disagree with its lines is refused', False)
    except Refused as e:
        arm('A5 RED: a hunk header whose counts disagree is refused (%s)' % str(e)[:50], 'holds' in str(e))
    edited = dt.replace(b"+  len = strlen(name)", b"+  len = strlen(name) ", 1)
    try:
        map_pair(diff, old, new, {diff: edited, '__regen__': True})
        arm('A6 RED: a diff that is not the regenerated upstream diff is refused', False)
    except Refused as e:
        arm('A6 RED: an edited diff is refused (%s)' % str(e)[:50], 'regenerated' in str(e))
    arm('A7 the edit A6 plants really changed the bytes', edited != dt)
    print('hunk_locs selftest: %d/%d' % (passed, arms))
    return 0 if passed == arms else 1


def main(argv):
    if '--selftest' in argv:
        return selftest()
    try:
        body = render()
    except Refused as e:
        print('hunk_locs: REFUSED, %s' % e, file=sys.stderr)
        return 1
    if '--check' in argv:
        p = argv[argv.index('--check') + 1]
        same = open(p, encoding='utf-8').read() == body
        print('hunk_locs: %s %s' % ('EQUAL' if same else 'DIFFERS from the regenerated map:', p))
        return 0 if same else 1
    p = argv[argv.index('--out') + 1] if '--out' in argv else OUT
    with open(p, 'x', encoding='utf-8') as f:
        f.write(body)
    print('hunk_locs: wrote %s (%d lines)' % (p, body.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
