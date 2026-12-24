#!/usr/bin/env python3
"""own_axiom_lines_two_pass.py LOGDIR [NEWLOG] : the own axiom lines of the ten modules of the two passes (the seven of rows 1138 to 1147, CallerImage, OneRun, and since row 1159's second pin RanKv, which two of them import), each from its green log.
Without NEWLOG: prints, per module, its green log, the number of its own axiom lines there and the sha256/16 of those lines joined.
With NEWLOG: the same from NEWLOG, and EQUAL or DIFFERENT per module against the green log (byte for byte, in order);
rc 1 when a module is DIFFERENT, when the new log holds an error, or when its EXIT line is not 0 (until row 1159 the rc was 0 whatever it found)."""
import hashlib
import os
import re
import sys

GREEN = [('TwoPass', 'bf-1529'), ('TwoPassCode', 'bf-1530'), ('TwoPassFrame', 'bf-1533'), ('TwoPassCodeAt', 'bf-1535'),
         ('TwoPassImage', 'bf-1537'), ('TwoPassImageOnly', 'bf-1539'), ('CallerCode', 'bf-1543'), ('CallerImage', 'bf-1547'), ('OneRun', 'bf-1549'),
         ('RanKv', 'bf-1527')]  # the tenth, since row 1159's second pin: its header changes there, and TwoPass and TwoPassCode import it


def own(log, mod):
    pre = 'info: Brownfield/S2B/%s.lean:' % mod
    out = []
    for ln in open(log, encoding='utf-8', errors='replace').read().split('\n'):
        if ln.startswith(pre) and ('depends on axioms' in ln or 'does not depend on any axioms' in ln):
            out.append(ln)
    return out


def errs(log):
    t = open(log, encoding='utf-8', errors='replace').read()
    a = len(re.findall(r':[0-9]+:[0-9]+: error(\([^)]*\))?:', t))
    b = len(re.findall(r'(?m)^error: .*:[0-9]+:[0-9]+:', t))
    return a, b, re.findall(r'saltbuild EXIT=[0-9]+', t)[-1:] or ['NO EXIT LINE']


d = sys.argv[1]
new = sys.argv[2] if len(sys.argv) > 2 else None
tot = 0
bad = 0
for mod, g in GREEN:
    o = own(os.path.join(d, g + '.log'), mod)
    h = hashlib.sha256('\n'.join(o).encode()).hexdigest()[:16]
    kinds = sorted(set(re.sub(r"^.*?(depends on axioms: |does not depend)", r'\1', x) for x in o))
    tot += len(o)
    line = '%-17s %s own=%2d sha256/16=%s sets=%s' % (mod, g, len(o), h, kinds)
    if new:
        n = own(new, mod)
        same = (n == o)
        bad += (not same)
        line += ' :: new own=%d %s' % (len(n), 'EQUAL' if same else 'DIFFERENT')
    print(line)
print('total own lines in the green logs: %d' % tot)
if new:
    a, b, e = errs(new)
    t = open(new, encoding='utf-8', errors='replace').read()
    for mod, _ in GREEN:
        m = re.findall(r'(?m)^(\S+) \[[0-9]+/[0-9]+\] (\w+) Brownfield\.S2B\.%s(?: \(([^)]*)\))?$' % mod, t)
        print('  %-17s lake line(s): %s' % (mod, m))
    print('new log: errors %d (file:line:col: error) + %d (error: file:line:col), %s; modules DIFFERENT: %d' % (a, b, e[0], bad))
    sys.exit(1 if (bad or a or b or e[0] != 'saltbuild EXIT=0') else 0)
