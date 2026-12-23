#!/usr/bin/env python3
"""mk_ground2_reds.py — STATUS-vir row 744 step 2 (PREDICTIONS-HARDENED-GS-2): generate the step's two reds from its two
hand-written objects, each by ONE replacement whose needle must occur exactly once, and print each red's predicted sites
(1-based line : 0-based codepoint column, Lean's form; the finder is mk_sumcopy_wit_j.py's, which read row 740's :29:74).
  red 3  attempts/X86WitSfGMutB.lean  from Brownfield/S2B/X86WitSfG.lean: bytesSk_lt's bound 2 ^ 40 -> 2 ^ 16;
         site: the `decide` on the line after `theorem bytesSk_lt`.
  red 4  attempts/X86WitLandMutU.lean from Brownfield/X86WitLand.lean: cWU's input `eU 5` -> `eU 6`;
         sites: the `stepsWU` token on each line, within an `example` that applies u32_add_x86_run or u32_add_x86_concrete5,
         where that token first occurs (one per example).
usage: python3 -I tools/mk_ground2_reds.py [--dry DIR] [--check]   (run from brownfield/)
Refusals (rc 2): a needle not found exactly once; a site not found. LIMITS: text only; whether Lean reports the error at the
printed site is the red build's question (GG3).
Red 3's source is read AT ITS GENERATION COMMIT 796f352e (row 939, 2026-12-08): 607bf74f, two minutes later, split
`bytesSk_lt` into `bytesSk_eq` and a small bound (row 744 step 2b), so the tip has no needle, and from then on `--check`
refused here (rc 2) before it reached red 4. Red 3 is superseded by red 3' (tools/mk_ground2b_red.py, at the tip); this
file's check confirms that red 3 is still what it was generated from. Red 4's source is read at the tip."""
import os
import re
import subprocess
import sys

GEN3 = '796f352e62e703f49dff381a0669c0e70a0611aa'   # the commit that wrote X86WitSfG.lean and red 3 together

REDS = [  # src, dst, needle, replacement, header, the revision src is read at (None: the working tree)
    ('Brownfield/S2B/X86WitSfG.lean', 'attempts/X86WitSfGMutB.lean',
     '(lower2T Γf (eTyF 2) []).1) < 2 ^ 40 := by\n  decide +kernel',
     '(lower2T Γf (eTyF 2) []).1) < 2 ^ 16 := by\n  decide +kernel',
     '-- MUTANT (row 744 step 2, GG3 red 3): X86WitSfG with bytesSk_lt bound 2 ^ 40 -> 2 ^ 16\n', GEN3),
    ('Brownfield/X86WitLand.lean', 'attempts/X86WitLandMutU.lean',
     'def cWU : Config := (eU 5, Store.empty)', 'def cWU : Config := (eU 6, Store.empty)',
     '-- MUTANT (row 744 step 2, GG3 red 4): X86WitLand with the u32 run at eU 6, the examples at a = 5\n', None),
]


def die(msg):
    print('mk_ground2_reds: REFUSED: ' + msg, file=sys.stderr)
    sys.exit(2)


def sites_b(text):
    ls = text.split('\n')
    for i, l in enumerate(ls):
        if l.startswith('theorem bytesSk_lt '):
            c = ls[i + 1].find('decide')
            if c < 0:
                die('red 3: no decide after bytesSk_lt')
            return ['%d:%d' % (i + 2, c)]
    die('red 3: no bytesSk_lt')


def sites_u(text):
    """In each `example` block (from its line to the next blank line) naming u32_add_x86_run or u32_add_x86_concrete5, the first
    line carrying the token stepsWU, and its column."""
    ls = text.split('\n')
    out = []
    i = 0
    while i < len(ls):
        if ls[i].startswith('example'):
            j = i
            block = []
            while j < len(ls) and ls[j].strip() != '':
                block.append(j)
                j += 1
            body = '\n'.join(ls[k] for k in block)
            if re.search(r"(?<![\w'])(u32_add_x86_run|u32_add_x86_concrete5)(?![\w'])", body):
                for k in block:
                    m = re.search(r"(?<![\w'])stepsWU(?![\w'])", ls[k])
                    if m:
                        out.append('%d:%d' % (k + 1, m.start()))
                        break
                else:
                    die('red 4: a u32 example without stepsWU')
            i = j
        else:
            i += 1
    if len(out) != 2:
        die('red 4: %d u32 examples (2 expected)' % len(out))
    return out


def main(argv):
    dry = argv[argv.index('--dry') + 1] if '--dry' in argv else None
    bad = 0
    for src, dst, needle, repl, head, rev in REDS:
        if rev:
            r = subprocess.run(['git', 'show', '%s:./%s' % (rev, src)], capture_output=True)
            if r.returncode != 0:
                die('%s: git show %s rc %d' % (src, rev[:8], r.returncode))
            t = r.stdout.decode('utf-8')
            print('%s: source read at %s (red 3, superseded at the tip by tools/mk_ground2b_red.py)' % (src, rev[:8]))
        else:
            t = open(src, encoding='utf-8').read()
        n = t.count(needle)
        if n != 1:
            die('%s: needle occurs %d times (exactly 1 required)' % (src, n))
        out = head + t.replace(needle, repl)
        s = sites_b(out) if 'MutB' in dst else sites_u(out)
        print('%s sites: %s' % (dst, ', '.join(s)))
        if '--check' in argv:
            cur = open(dst, encoding='utf-8').read() if os.path.exists(dst) else None
            print('check %s: %s' % (dst, 'EQUAL' if cur == out else 'DIFFER'))
            bad += cur != out
            continue
        p = os.path.join(dry, dst) if dry else dst
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'w' if dry else 'x', encoding='utf-8') as f:
            f.write(out)
        print('wrote %s (%d lines)' % (p, out.count('\n')))
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
