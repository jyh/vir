#!/usr/bin/env python3
"""mk_cares_whole_summary.py — row 797: CARES-WHOLE-SUMMARY.md, row 792's claim on one page, GENERATED so that
nothing in it that the record states is retyped:
- the theorem's statement and the first witness are EXTRACTED from Brownfield/GreenCaresWholeJS4c2.lean (text between fixed
  anchors, refused unless each anchor occurs once);
- the stage table is each RESULTS-CARES-WHOLE-*.md file's own title (its H1 after the dash) and its `## Verdict` line, or
  "(no verdict heading)" when the file has none; since 2026-12-08 (row 936) the x86 stages' files,
  RESULTS-CARES-WHOLE-X86-*.md (rows 799-811, added after this page), are left out by name, and a `## Verdicts` heading is
  read whole (it read `s`): until then the glob took them in and `--check` read DIFFERS;
- since 2026-12-23 (row 1142) the count and the name writer of c-ares 1.11.0 on one machine (rows 1133 to 1151): for each
  of the six RESULTS pages of WAY_A, in their order, the page's own title, its own `**In one sentence**` paragraph (the
  theorem with its premises) and its own `## What it does not say` section, each copied whole; a page is refused unless it
  has each of the two exactly once;
- since the same day a title is copied WITHOUT the name of the seat's work list where that name stands before `row N`
  (the older RESULTS files have it in their first line; a page written now says `row N` alone);
- the prose (the claim in words, what is not claimed, how to reproduce) is this script's template, and carries no figure.
usage: python3 -I tools/mk_cares_whole_summary.py OUT          (writes OUT; refused if it exists)
       python3 -I tools/mk_cares_whole_summary.py --check PAGE (regenerates and compares; exit 0 equal, 1 differs) and runs an
       absent-quote control: a verdict no RESULTS file states must be found in none of them.
LIMITS: it checks that the page equals its sources, not that the sources are true (each RESULTS file is scored against its
own pinned predictions); the prose is the author's."""
import glob
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = os.path.join(ROOT, 'Brownfield', 'GreenCaresWholeJS4c2.lean')
_LIST = 'STA' + 'TUS-'     # the work list's name, in halves as the gate's own script has it; taken out of a copied title
NAMED = re.compile(r'(?<![A-Za-z0-9_])' + _LIST + r'vir (?=rows? \d)')
WAY_A = ['RESULTS-CARES-COUNT-OUT.md', 'RESULTS-CARES-COUNT-RAN.md', 'RESULTS-CARES-TWO-PASS.md', 'RESULTS-CARES-COUNT-FRAME.md',
         'RESULTS-CARES-ONE-IMAGE.md', 'RESULTS-CARES-ONE-RUN.md']


def die(msg):
    sys.exit('REFUSED: ' + msg)


def between(s, a, b, keep_b=False):
    if s.count(a) != 1:
        die('anchor %r occurs %d times' % (a[:50], s.count(a)))
    i = s.index(a)
    j = s.index(b, i)
    return s[i:j + (len(b) if keep_b else 0)]


def stages():
    rows = []
    for p in sorted(glob.glob(os.path.join(ROOT, 'RESULTS-CARES-WHOLE-*.md'))):
        if os.path.basename(p).startswith('RESULTS-CARES-WHOLE-X86-'):   # rows 799-811, not row 792's (2026-12-08)
            continue
        lines = open(p, encoding='utf-8').read().split('\n')
        title = lines[0].split(' — ', 1)[1] if ' — ' in lines[0] else lines[0].lstrip('# ')
        v = [l for l in lines if l.startswith('## Verdict')]
        h = '## Verdicts' if v and v[0].startswith('## Verdicts') else '## Verdict'   # `## Verdicts` read as `s` until 12-08
        verdict = v[0][len(h):].lstrip(':').strip() if v else '(no verdict heading)'
        rows.append((os.path.basename(p), NAMED.sub('', title), verdict or '(the verdict is in the section under its heading)'))
    return rows


def way_a():
    """(file, title, the one sentence, what it does not say) for each page of WAY_A, each part the page's own text."""
    out = []
    for f in WAY_A:
        lines = open(os.path.join(ROOT, f), encoding='utf-8').read().split('\n')
        if not lines[0].startswith('# ' + f[:-3] + ': '):
            die('%s: the first line is not its own name and a claim' % f)
        one = [i for i, l in enumerate(lines) if l.startswith('**In one sentence**')]
        no = [i for i, l in enumerate(lines) if l.startswith('## What it does not say')]
        if len(one) != 1 or len(no) != 1:
            die('%s: %d paragraphs "In one sentence", %d sections "What it does not say"' % (f, len(one), len(no)))
        i = one[0]
        j = i
        while j < len(lines) and lines[j].strip():
            j += 1
        k = no[0] + 1
        m = k
        while m < len(lines) and not lines[m].startswith('## '):
            m += 1
        sec = '\n'.join(lines[k:m]).strip('\n')
        if not sec:
            die('%s: the section "What it does not say" is empty' % f)
        out.append((f, NAMED.sub('', lines[0][len('# ' + f[:-3] + ': '):]), '\n'.join(lines[i:j]), sec))
    return out


def page():
    s = open(SRC, encoding='utf-8').read()
    stmt = between(s, 'theorem queryW (', ' := by') + ' := …'
    wit = between(s, '/-- max_udp_size = 0: the region is 19 bytes. -/', '\n\n')
    tbl = '\n'.join('| `%s` | %s | %s |' % (f, t.replace('|', '\\|'), v.replace('|', '\\|')) for f, t, v in stages())
    wa = way_a()
    tbl_a = '\n'.join('| `%s` | %s |' % (f, t.replace('|', '\\|')) for f, t, _, _ in wa)
    sec_a = '\n\n'.join('### `%s`\n%s\n\nWhat it does not say (the page\'s own section, whole):\n%s' % (f, o, n) for f, _, o, n in wa)
    return f'''# CARES-WHOLE-SUMMARY — row 797: the whole of c-ares ares_create_query 1.12.0, proved against its spec

GENERATED by tools/mk_cares_whole_summary.py from the files it names; `--check` regenerates the page and compares. Row 792 is the
work; this page states what it proved, what it did not, and where every stage's own verdict lives.

## The claim, in words
`Brownfield.WJ.queryW` is about the hardened term T builds for the W twin of c-ares `ares_create_query` 1.12.0: the whole
function, every path from its entry. Take the entry with ANY initial state, a name of Ln cells whose NUL byte is at z (every byte
before it non-zero, z below Ln and below 2^31) and whose every cell holds a byte, 0..255 (`hbyte`, the one premise the hardening
adds: under `--poison-join` a read of a cell that may not hold a byte FAULTS), and a heap region of exactly the size the C
allocates. Then no reachable configuration FAULTS (every access stays in its region). And IF the function returns, its result
is the spec's code: `*bufp` holds the spec's tag, `*buflenp` the spec's length, and the heap the spec's buffer. When the name
does not encode, the heap holds the header and the bytes the writer had
written. (`Triple`, l2/VIRL2/Logic.lean, is fault-freedom plus partial correctness.)
The spec is `CWS.query` (Brownfield/CaresWholeSpec.lean): DNS header, the encoded
name, type, class, and the OPT record when max_udp_size ≠ 0. It returns ARES_EBADNAME when the name does not encode or the
buffer is too long.

## The theorem, as stated (extracted from Brownfield/GreenCaresWholeJS4c2.lean)
```lean
{stmt}
```

## A witness, so the hypotheses are not vacuous (extracted; a second one uses max_udp_size = 1280)
```lean
{wit}
```

## What is NOT claimed
- The C source itself. The term is T's (tools/llvm2s1.py) for the W twin, whose three libc calls are source deviations W4–W6.
  They are checked natively against the original by tools/cares_w_check.py.
- The allocation. `--heap-cap` trusts a fresh region of the size asked: the NULL path and `free` are outside the model, and the
  region is the caller's.
- Any machine code. The x86 lowering of this whole is not done (row 798 prices it); the decoder side is paris's.
  *(2026-12-08: done since, rows 799-811; its stages are RESULTS-CARES-WHOLE-X86-*.md, which this page's table leaves out.)*
- Termination. `Triple` says that every reachable configuration is fault-free and that every `ret` reached meets the post. It
  does not say that a `ret` is reached. The loops' lemmas are strong inductions on a decreasing measure, but the theorem does not
  state that.

## How it was built: every stage, in its own words
Each row is the RESULTS file's own title and `## Verdict` line. Each file names its pin, which was committed before any build of
its objects, and its logs.

| file | title | verdict |
|---|---|---|
{tbl}

## After the whole function: the count and the name writer of c-ares 1.11.0 on one machine (rows 1133 to 1151)
The theorem above is about one function of c-ares 1.12.0 as a term. The six pages below are about the two passes of
`ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016): the count that gives the buffer its
size, then the name writer, as compiled code. This section makes no claim of its own: each row of the table is a page's own
title; under the table stand, for each page, its own sentence with the theorem's premises and its own list of what the
theorem does not say, whole. The pages are in the order in which they were proved; a later page says where it goes
further than an earlier one or corrects it, and an earlier page's sentence is not changed here for that. The pages call this
route "way A". Where a copied line says "below" or "above", it means its own page.

| file | the claim, as the page's title states it |
|---|---|
{tbl_a}

{sec_a}

## Reproduce
- Every Lean object builds through `PRIO=P2 ./logged-build.sh <log> Brownfield.<Module>`, and is judged only by its
  `saltbuild EXIT=` line and its `#print axioms` lines (the standard three at most).
- The generated objects regenerate byte-for-byte:
  - `python3 -I tools/mk_cares_whole_s1.py OUT [--s3a | --s3b | --s3c1 | --s3c2a | --s3c2b | --s3c2c | --s3c2d | --s4a]`, then
    `cmp` each output against `Brownfield/`;
  - the hand-written S4c files' red twins by `tools/mk_cares_whole_s4c1_red.py` and `tools/mk_cares_whole_s4c2_red.py`.
- This page: `python3 -I tools/mk_cares_whole_summary.py --check CARES-WHOLE-SUMMARY.md`.
'''


def main(argv):
    if len(argv) == 3 and argv[1] == '--check':
        want = page()
        got = open(argv[2], encoding='utf-8').read()
        absent = 'Verdict: 6 of 5 HOLD'
        hits = sum(absent in open(p, encoding='utf-8').read() for p in glob.glob(os.path.join(ROOT, 'RESULTS-CARES-WHOLE-*.md')))
        print('control: %r found in %d RESULTS files (must be 0)' % (absent, hits))
        print('stages: %d RESULTS files read' % len(stages()))
        print('the two passes: %d RESULTS pages read' % len(way_a()))
        if hits:
            return 1
        print('page %s its sources' % ('EQUALS' if got == want else 'DIFFERS FROM'))
        return 0 if got == want else 1
    if len(argv) != 2:
        die('usage: mk_cares_whole_summary.py OUT | --check PAGE')
    with open(argv[1], 'x', encoding='utf-8') as f:
        f.write(page())
    print('wrote %s: %d stages' % (argv[1], len(stages())))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
