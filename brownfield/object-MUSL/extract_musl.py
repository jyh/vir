"""STATUS-vir row 833 (SURVEY-S2B-EIGHTH, a survey READING, not an intake): write the two VULNERABLE musl functions as T reads them.
Refuses any blob but the two named (git's blob sha, computed here). musl is MIT (COPYRIGHT.musl.v1.1.1, kept whole beside them;
src/network/ is not among its listed exceptions).
  - dn_expand.c from dn_expand.c.v1.1.1.upstream (blob 96adf37e4a9f, CVE-2014-3484) under D1 ONLY: the line `#include "libc.h"`
    (musl-internal) and the line `weak_alias(__dn_expand, dn_expand);` are dropped. Every other byte is kept.
  - inet_pton.c from inet_pton.c.v1.1.7.upstream (blob 4496b47b6d6c, CVE-2015-1817), byte for byte (no deviation).
usage: python3 -I extract_musl.py <this directory>   (outputs opened 'x')"""
import hashlib
import os
import sys

d = sys.argv[1]
WANT = {'dn_expand.c.v1.1.1.upstream': '96adf37e4a9f3bd54fb29500726db7fbc728d73e',
        'inet_pton.c.v1.1.7.upstream': '4496b47b6d6ccaa20ae3dd0ec8a363f54694375d'}


def blob(path):
    raw = open(path, 'rb').read()
    return raw, hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest()


src = {}
for name, sha in WANT.items():
    raw, got = blob(os.path.join(d, name))
    assert got == sha, (name, got)
    src[name] = raw.decode('utf-8')

lines = src['dn_expand.c.v1.1.1.upstream'].split('\n')
drop = [l for l in lines if l == '#include "libc.h"' or l.startswith('weak_alias(__dn_expand,')]
assert len(drop) == 2, drop
out = {'dn_expand.c': '\n'.join(l for l in lines if l not in drop),
       'inet_pton.c': src['inet_pton.c.v1.1.7.upstream']}
for name, text in out.items():
    with open(os.path.join(d, name), 'x', encoding='utf-8') as f:
        f.write(text)
print('wrote dn_expand.c (dropped %d lines) and inet_pton.c (verbatim)' % len(drop))
