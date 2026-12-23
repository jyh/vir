#!/usr/bin/env python3
"""mk_cares_a1.py — STATUS-vir row 762 stage 1 (DESIGN-CARES-AGENT-FIX, candidate A1): the AGENT-WRITTEN fix's source objects.

usage: python3 -I tools/mk_cares_a1.py   (run from brownfield/; every output is written with mode 'x')

A1 is applied to the PINNED upstream blob (c-ares ares_create_query.c at cares-1_11_0, blob a34dda7d…, checked by git's blob
hash) and, identically, to the extraction object-CARES/cares_count.c (upstream :101-113 verbatim). Each edit's `old` must occur
exactly ONCE in its file (refused otherwise):
  E1 (the fix)      `  if (*name && *(p - 1) != '.')`  ->  `  if (*name)`
  E2 (its comment)  the comment's last sentence, which E1 makes false, rewritten within the same line;
and in the extraction only: its two header lines (what the file is, same line count) and the function's name (`cares_count_a1`,
so T's term is `tl_cares_count_a1_…`, beside the plain one). Writes:
  object-CARES/ares_create_query.c.cares-1_11_0.agentA1   the patched upstream file (the packet's diff is against it)
  object-CARES/cares_count_a1.c                           the patched extraction
  packets/cares-CVE-2016-5180-agentA1.diff                `diff -u --label a/ares_create_query.c --label b/…` of the two blobs
Checks: line counts equal before and after (so no debug line number moves); every patched upstream line of :101-113 occurs
verbatim in the patched extraction, in order; the diff has exactly one hunk."""
import hashlib
import os
import subprocess
import sys

OBJ = 'object-CARES'
UP = os.path.join(OBJ, 'ares_create_query.c.cares-1_11_0.upstream')
PIN = 'a34dda7de6de6d3280d7ec5c952fd72b32e96fe2'
AGENT = os.path.join(OBJ, 'ares_create_query.c.cares-1_11_0.agentA1')
EXT, EXT_A1 = os.path.join(OBJ, 'cares_count.c'), os.path.join(OBJ, 'cares_count_a1.c')
DIFF = os.path.join('packets', 'cares-CVE-2016-5180-agentA1.diff')
EDITS = [
    ("  if (*name && *(p - 1) != '.')", '  if (*name)'),
    ('   * period.  So add 1 unless name is empty or ends with a period.',
     "   * period.  Add 1 unless the name is empty: its final '.' may be escaped."),
]
EXT_ONLY = [
    ('/* Extracted by extract_cares.py (STATUS-vir row 708) from c-ares ares_create_query.c at cares-1_11_0',
     '/* Made by tools/mk_cares_a1.py (STATUS-vir row 762) from extract_cares.py\'s cut of ares_create_query.c at cares-1_11_0'),
    (' * the VULNERABLE size computation, lines 101-113 verbatim (CVE-2016-5180: it under-counts a name ending in an escaped dot). */',
     ' * the size computation, lines 101-113, with the AGENT-WRITTEN fix A1 (DESIGN-CARES-AGENT-FIX: the last length byte always). */'),
    ('\ncares_count(const char *name)\n', '\ncares_count_a1(const char *name)\n'),
]


def die(msg):
    raise SystemExit('mk_cares_a1: REFUSED, ' + msg)


def apply(s, edits, what):
    for old, new in edits:
        if s.count(old) != 1:
            die('%s: %r occurs %d times' % (what, old[:60], s.count(old)))
        s = s.replace(old, new, 1)
    return s


def main():
    data = open(UP, 'rb').read()
    if hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != PIN:
        die('%s is not blob %s' % (UP, PIN))
    up = data.decode('utf-8')
    ag = apply(up, EDITS, 'upstream')
    ex = open(EXT, encoding='utf-8').read()
    ea = apply(apply(ex, EDITS, 'extraction'), EXT_ONLY, 'extraction header/name')
    for a, b, w in ((up, ag, 'upstream'), (ex, ea, 'extraction')):
        if a.count('\n') != b.count('\n'):
            die('%s line count %d -> %d' % (w, a.count('\n'), b.count('\n')))
    sl, el = ag.split('\n')[100:113], ea.split('\n')
    k = 0
    for line in sl:
        while k < len(el) and el[k] != line:
            k += 1
        if k == len(el):
            die('patched upstream line %r is not in the patched extraction in order' % line)
        k += 1
    for p, s in ((AGENT, ag), (EXT_A1, ea)):
        with open(p, 'x', encoding='utf-8') as f:
            f.write(s)
    r = subprocess.run(['diff', '-u', '--label', 'a/ares_create_query.c', '--label', 'b/ares_create_query.c', UP, AGENT],
                       capture_output=True)
    if r.returncode != 1:
        die('diff rc %d' % r.returncode)
    hunks = r.stdout.decode('utf-8').count('\n@@ ')
    if hunks != 1:
        die('the agent diff has %d hunks' % hunks)
    with open(DIFF, 'xb') as f:
        f.write(r.stdout)
    print('mk_cares_a1: wrote %s, %s, %s (%d bytes, 1 hunk); lines %d / %d unchanged' % (
        AGENT, EXT_A1, DIFF, len(r.stdout), up.count('\n'), ex.count('\n')))
    print(r.stdout.decode('utf-8'))


if __name__ == '__main__':
    main()
