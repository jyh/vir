"""Row 832: (1) a second MUTANT for open_census's selftest: an `open` joins EVERY indented non-blank line (no name test); the
control arm S7 must red under it. (2) The RE-CENSUS: every .lean file under Brownfield/ and attempts/, read by row 759's reading
and by row 832's; the files whose opens differ are listed, and the census (row 832's reading) is run on each of them.
usage: python3 -I tools/open_census_recensus.py <brownfield dir>"""
import contextlib
import io
import os
import sys

root = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(root, 'tools'))
import open_census as oc  # noqa: E402

# (1) the S7 mutant
fixed = oc.continues_open
oc.continues_open = lambda line, buf: line[:1].isspace() and bool(line.split('--')[0].strip())
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    rc = oc.selftest()
oc.continues_open = fixed
fails = [l.strip() for l in buf.getvalue().splitlines() if l.strip().startswith('FAIL')]
print('MUTANT join-every-indented-line: selftest rc %d; FAIL arms %s' % (rc, [f.split()[1] for f in fails]))

# (2) the re-census
files = []
for sub in ('Brownfield', 'attempts'):
    for dp, dn, fn in os.walk(os.path.join(root, sub)):
        dn.sort()
        for f in sorted(fn):
            if f.endswith('.lean'):
                files.append(os.path.join(dp, f))
print('population: %d .lean files under Brownfield/ and attempts/' % len(files))
changed = []
for p in files:
    text = open(p, encoding='utf-8', errors='replace').read()
    new = oc.opens_of(text)
    cur = oc.open_lines
    oc.open_lines = oc.open_lines_759
    try:
        old = oc.opens_of(text)
    finally:
        oc.open_lines = cur
    if new[:2] != old[:2]:
        added = [w for w in new[0] if w not in old[0]]
        dropped = [w for w in old[0] if w not in new[0]]
        changed.append((os.path.relpath(p, root), added, dropped, len(new[1]) - len(old[1])))
print('files whose opens differ (row 759 vs row 832): %d' % len(changed))
for rel, added, dropped, dn in changed:
    print('  %s  +whole %s  -whole %s  named %+d' % (rel, added, dropped, dn))
if changed:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = oc.main(['open_census'] + [os.path.join(root, c[0]) for c in changed])
    out = buf.getvalue()
    for l in out.splitlines():
        if l.strip().startswith(('COLLIDES', 'SHADOWED', 'REDECLARED')) or l.startswith('open_census:'):
            print('  ' + l.strip()[:300])
    print('census over the changed files: rc %d' % rc)
