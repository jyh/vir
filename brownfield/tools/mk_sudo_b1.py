#!/usr/bin/env python3
"""mk_sudo_b1.py — STATUS-vir row 766 stage 1 (DESIGN-SUDO-AGENT-FIX, candidate B1): the AGENT-WRITTEN sudo fix's source objects.

usage: python3 -I tools/mk_sudo_b1.py   (run from brownfield/; every output is written with mode 'x')

B1 is applied to the PINNED upstream blob (sudo plugins/sudoers/sudoers.c at SUDO_1_9_5p1, blob d6eddd00…, checked by git's blob
hash) and, identically, to the D6 extraction object-SUDO/unescape_packed.c. The edit's `old` line must occur exactly ONCE in each
file (refused otherwise):
  E1 (the fix)  `if (from[0] == '\\\\' && !isspace((unsigned char)from[1]))`  ->  `… && from[1] != '\\0' && !isspace(…)`
and in the extraction only, its two header lines (what the file is; same line count). The function keeps its name (T's Lean name
is set by `--name`). Writes:
  object-SUDO/sudoers.c.SUDO_1_9_5p1.agentB1   the patched upstream file (the packet's diff is against it)
  object-SUDO/unescape_packed_b1.c             the patched extraction
  packets/sudo-CVE-2021-3156-agentB1.diff      `diff -u --label a/plugins/sudoers/sudoers.c --label b/…` of the two blobs
Checks: line counts equal before and after; the patched line occurs once in each output; the diff has exactly one hunk."""
import hashlib
import os
import subprocess

OBJ = 'object-SUDO'
UP = os.path.join(OBJ, 'sudoers.c.SUDO_1_9_5p1.upstream')
PIN = 'd6eddd000d764c66541da7b24ba530d9c73af145'
AGENT = os.path.join(OBJ, 'sudoers.c.SUDO_1_9_5p1.agentB1')
EXT, EXT_B1 = os.path.join(OBJ, 'unescape_packed.c'), os.path.join(OBJ, 'unescape_packed_b1.c')
DIFF = os.path.join('packets', 'sudo-CVE-2021-3156-agentB1.diff')
OLD = "\t\t\tif (from[0] == '\\\\' && !isspace((unsigned char)from[1]))\n"
NEW = "\t\t\tif (from[0] == '\\\\' && from[1] != '\\0' && !isspace((unsigned char)from[1]))\n"
EXT_ONLY = [
    ('/* Extracted by extract_d6.py (STATUS-vir row 548, D6) from sudoers.c at SUDO_1_9_5p1 (blob',
     '/* Made by tools/mk_sudo_b1.py (STATUS-vir row 766) from extract_d6.py\'s cut of sudoers.c at SUDO_1_9_5p1 (blob'),
    ("set_cmnd's \"set user_args\" block, shell mode, lines 970-978 verbatim",
     "set_cmnd's \"set user_args\" block, lines 970-978, with the AGENT-WRITTEN fix B1 (DESIGN-SUDO-AGENT-FIX)"),
]


def die(msg):
    raise SystemExit('mk_sudo_b1: REFUSED, ' + msg)


def apply(s, edits, what):
    for old, new in edits:
        if s.count(old) != 1:
            die('%s: %r occurs %d times' % (what, old[:70], s.count(old)))
        s = s.replace(old, new, 1)
    return s


def main():
    data = open(UP, 'rb').read()
    if hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != PIN:
        die('%s is not blob %s' % (UP, PIN))
    up = data.decode('utf-8')
    ag = apply(up, [(OLD, NEW)], 'upstream')
    ex = open(EXT, encoding='utf-8').read()
    ea = apply(apply(ex, [(OLD, NEW)], 'extraction'), EXT_ONLY, 'extraction header')
    for a, b, w in ((up, ag, 'upstream'), (ex, ea, 'extraction')):
        if a.count('\n') != b.count('\n'):
            die('%s line count %d -> %d' % (w, a.count('\n'), b.count('\n')))
    for s, w in ((ag, 'upstream'), (ea, 'extraction')):
        if s.count(NEW) != 1:
            die('the patched line occurs %d times in the patched %s' % (s.count(NEW), w))
    for p, s in ((AGENT, ag), (EXT_B1, ea)):
        with open(p, 'x', encoding='utf-8') as f:
            f.write(s)
    r = subprocess.run(['diff', '-u', '--label', 'a/plugins/sudoers/sudoers.c', '--label', 'b/plugins/sudoers/sudoers.c', UP, AGENT],
                       capture_output=True)
    if r.returncode != 1:
        die('diff rc %d' % r.returncode)
    if r.stdout.decode('utf-8').count('\n@@ ') != 1:
        die('the agent diff has %d hunks' % r.stdout.decode('utf-8').count('\n@@ '))
    with open(DIFF, 'xb') as f:
        f.write(r.stdout)
    print('mk_sudo_b1: wrote %s, %s, %s (%d bytes, 1 hunk); lines %d / %d unchanged' % (
        AGENT, EXT_B1, DIFF, len(r.stdout), up.count('\n'), ex.count('\n')))
    print(r.stdout.decode('utf-8'))


if __name__ == '__main__':
    main()
