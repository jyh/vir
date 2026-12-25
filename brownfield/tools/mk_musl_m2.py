#!/usr/bin/env python3
"""mk_musl_m2.py — STATUS-vir row 863 (route step 1 for DESIGN-MUSL-AGENT-FIX's choice M2): the AGENT-WRITTEN fix M2's sources.

usage: python3 -I tools/mk_musl_m2.py   (run from brownfield/; every output is written with mode 'x')

M2's edits are IMPORTED from tools/musl_fix_candidates.py (its CANDIDATES row 'M2': ROOM then SELF, the tuples its census built
and scored; never retyped here) and applied by exact replacement, each `old` exactly ONCE (refused otherwise), to:
  object-MUSL/dn_expand.c.v1.1.1.upstream   musl v1.1.1 src/network/dn_expand.c, checked against blob 96adf37e… by git's hash
  object-MUSL/dn_expand.c                   extract_musl.py's cut of it under D1
Writes:
  object-MUSL/dn_expand.c.v1.1.1.agentM2    the patched upstream file (the packet's diff is against it)
  object-MUSL/dn_expand_m2.c                the patched extraction; the function keeps its name, __dn_expand, as
                                            dn_expand_fixed.c does (T's term is named by its --name)
  packets/musl-CVE-2014-3484-agentM2.diff   `diff -u --label a/src/network/dn_expand.c --label b/src/network/dn_expand.c`,
                                            the labels of packets/musl-CVE-2014-3484.diff
Checks (refused otherwise):
  C1 the patched extraction equals musl_fix_candidates.patched('M2', …) byte for byte (the text row 861's census compiled);
  C2 D1 (the two lines extract_musl.py drops) applied to the unpatched upstream gives object-MUSL/dn_expand.c (this file's copy of
     the rule reproduces the recorded cut), and applied to the patched upstream gives the patched extraction (patch and cut commute);
  C3 the packet diff's removed/added line counts equal musl_fix_candidates.diff_counts on the extraction (derived, not typed).
The diff's hunk count is printed, not checked."""
import hashlib
import importlib.util
import os
import subprocess

OBJ = 'object-MUSL'
UP = os.path.join(OBJ, 'dn_expand.c.v1.1.1.upstream')
PIN = '96adf37e4a9f3bd54fb29500726db7fbc728d73e'
AGENT = os.path.join(OBJ, 'dn_expand.c.v1.1.1.agentM2')
EXT, EXT_M2 = os.path.join(OBJ, 'dn_expand.c'), os.path.join(OBJ, 'dn_expand_m2.c')
DIFF = os.path.join('packets', 'musl-CVE-2014-3484-agentM2.diff')
LABEL = 'src/network/dn_expand.c'


def die(msg):
    raise SystemExit('mk_musl_m2: REFUSED, ' + msg)


def load_mfc():
    spec = importlib.util.spec_from_file_location('musl_fix_candidates', os.path.join('tools', 'musl_fix_candidates.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def apply(s, edits, what):
    for old, new in edits:
        if s.count(old) != 1:
            die('%s: %r occurs %d times' % (what, old[:60], s.count(old)))
        s = s.replace(old, new, 1)
    return s


def d1(text):
    """extract_musl.py's D1: drop the line `#include "libc.h"` and the `weak_alias(__dn_expand, …` line, exactly two."""
    lines = text.split('\n')
    drop = [l for l in lines if l == '#include "libc.h"' or l.startswith('weak_alias(__dn_expand,')]
    if len(drop) != 2:
        die('D1 found %d lines to drop' % len(drop))
    return '\n'.join(l for l in lines if l not in drop)


def main():
    mfc = load_mfc()
    rows = [c for c in mfc.CANDIDATES if c[0] == 'M2']
    if len(rows) != 1:
        die('musl_fix_candidates has %d rows named M2' % len(rows))
    edits = rows[0][2]
    data = open(UP, 'rb').read()
    if hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest() != PIN:
        die('%s is not blob %s' % (UP, PIN))
    up = data.decode('utf-8')
    ag = apply(up, edits, 'upstream')
    ex = open(EXT, encoding='utf-8').read()
    em = apply(ex, edits, 'extraction')
    if em != mfc.patched('M2', edits):
        die('C1: the patched extraction differs from musl_fix_candidates.patched')
    if d1(up) != ex:
        die('C2: D1 of the upstream blob is not object-MUSL/dn_expand.c')
    if d1(ag) != em:
        die('C2: D1 of the patched upstream is not the patched extraction')
    for a, b, w in ((up, ag, 'upstream'), (ex, em, 'extraction')):
        print('mk_musl_m2: %s lines %d -> %d' % (w, a.count('\n'), b.count('\n')))
    for p, s in ((AGENT, ag), (EXT_M2, em)):
        with open(p, 'x', encoding='utf-8') as f:
            f.write(s)
    r = subprocess.run(['diff', '-u', '--label', 'a/' + LABEL, '--label', 'b/' + LABEL, UP, AGENT], capture_output=True)
    if r.returncode != 1:
        die('diff rc %d' % r.returncode)
    text = r.stdout.decode('utf-8')
    minus = sum(1 for l in text.split('\n') if l.startswith('-') and not l.startswith('---'))
    plus = sum(1 for l in text.split('\n') if l.startswith('+') and not l.startswith('+++'))
    _, dm, dp = mfc.diff_counts(em)
    if (minus, plus) != (dm, dp):
        die('C3: the packet diff is -%d +%d, musl_fix_candidates.diff_counts -%d +%d' % (minus, plus, dm, dp))
    with open(DIFF, 'xb') as f:
        f.write(r.stdout)
    print('mk_musl_m2: C1 C2 C3 hold; wrote %s, %s, %s (%d bytes, %d hunk(s), -%d +%d)' % (
        AGENT, EXT_M2, DIFF, len(r.stdout), text.count('\n@@ '), minus, plus))
    print(text)


if __name__ == '__main__':
    main()
