#!/usr/bin/env python3
"""RR1-RR5 (PREDICTIONS-S4-ROUTER.md): each comparison of the router's S4 must go red, where predicted.
usage: reds_router.py RUN86 WORKDIR [DECODE_EXE]      RR1 needs DECODE_EXE (XED) and clang, so a machine without them runs RR2 to RR5.
The images are read from out/ if s4-router.sh has made them there, else from image/. rc 0 iff every red is exactly as predicted."""
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
run86, work = sys.argv[1:3]
dec = sys.argv[3] if len(sys.argv) > 3 else None
os.makedirs(work, exist_ok=True)
img = {p: next(f for f in (f'{here}/out/{p}.P.bin', f'{here}/image/{p}.P.bin') if os.path.exists(f)) for p in ('router', 'routeru')}
worlds, expected = f'{here}/out/worlds.tsv', f'{here}/S4-ROUTER-EXPECTED.tsv'
E = [l.rstrip('\n').split('\t') for l in open(expected)][1:-1]
LEN = {l.split('\t')[0]: int(l.split('\t')[2].split()[0]) for l in open(worlds)}
ok = True


def sh(*a):
    return subprocess.run(a, capture_output=True, text=True)


def verdict(name, good, text):
    global ok
    ok &= good
    print(f'{name}: {"red as predicted" if good else "NOT AS PREDICTED"}: {text}')


def score(name, image, *more):
    """The worlds that disagree, as {name: (verdict, code)}, with the number of worlds run."""
    r = sh(sys.executable, f'{here}/score_router.py', run86, image, worlds, expected, f'{work}/{name}.tsv', *more)
    assert 'SCORE-END' in r.stdout, (r.stdout[-300:], r.stderr[-300:])
    T = [l.rstrip('\n').split('\t') for l in open(f'{work}/{name}.tsv')]
    col = {c: i for i, c in enumerate(T.pop(0))}
    return r.returncode, {t[0]: (t[col['verdict']], t[col['code']]) for t in T if t[col['compare']] != 'AGREE'}, len(T)


def patch(name, at, old, new):
    b = bytearray(open(img['router'], 'rb').read())
    assert b[at:at + len(old)] == old, (name, at, b[at:at + 8].hex())
    b[at:at + len(old)] = new
    open(f'{work}/{name}.bin', 'wb').write(b)
    return f'{work}/{name}.bin'


B = open(img['router'], 'rb').read()
if dec:
    L = [l.rstrip('\n').split('\t') for l in open(f'{here}/out/router.tsv', encoding='utf-8')]
    with open(f'{work}/rr1.tsv', 'w', encoding='utf-8') as f:
        for l in L:
            f.write('\t'.join(l[:3] + ['add rax, rdx'] + l[4:] if l[0] == 'P' and l[3] == 'add rax, rcx' else l) + '\n')
    for a in (['table', f'{work}/rr1.tsv', f'{work}/rr1.len'], ['image', f'{work}/rr1.tsv', f'{work}/rr1.len', f'{work}/rr1']):
        r = sh(sys.executable, f'{here}/asm.py', *a)
        assert r.returncode == 0, r.stderr[-300:]
    d = sh(dec, f'{work}/rr1.P.bin', L[0][1])
    open(f'{work}/rr1.dec', 'w').write(d.stdout)
    r = sh(sys.executable, f'{here}/compare.py', f'{work}/rr1.tsv', 'P', f'{work}/rr1.dec')
    m = re.search(r'agree (\d+) of (\d+), decoded \d+, differ (\d+)', r.stdout)
    verdict('RR1', r.returncode == 1 and m.groups() == ('718', '731', '13'), r.stdout.split('\n')[0])
    # the first jge of the listing is the first 0F 8D of the bytes, which is what RR2 patches
    i = next(l for l in L if l[3].startswith('!jcc ge'))
    assert int(i[1]) - int(L[0][1]) == B.index(b'\x0f\x8d')
    i = next(l for l in L if l[3] == 'mov rax, 24')
    assert int(i[1]) - int(L[0][1]) == B.index(b'\x48\xc7\xc0\x18\0\0\0')

rc, bad, n = score('rr2', patch('rr2', B.index(b'\x0f\x8d'), b'\x0f\x8d', b'\x0f\x8c'))
w = [e[0] for e in E if e[1] == 'w']
verdict('RR2', rc == 1 and all(bad.get(x, ('',))[0] == 'FAULT' for x in w), f'{len(bad)} of {n} worlds differ; class w: {[bad.get(x) for x in w]}')

rc, bad, n = score('rr3', patch('rr3', B.index(b'\x48\xc7\xc0\x18\0\0\0'), b'\x48\xc7\xc0\x18', b'\x48\xc7\xc0\x19'))
want = {x for x in LEN if LEN[x] == 24}
verdict('RR3', rc == 1 and set(bad) == want and len(want) == 597 and set(bad.values()) == {('DONE', '1')},
        f'{len(bad)} of {n} worlds differ, the LEN = 24 ones: {set(bad) == want}; they return {sorted(set(bad.values()))}')

rc, bad, n = score('rr4', img['router'], '--flip', 'a-23-1-1')
verdict('RR4', rc == 1 and set(bad) == {'a-23-1-1'}, f'{sorted(bad)} of {n} worlds')

rc, bad, n = score('rr5', img['routeru'], '--not-r4')
kinds = {}
for v, _ in bad.values():
    kinds[v] = kinds.get(v, 0) + 1
verdict('RR5', rc == 1 and n == 224 and len(bad) >= 1, f'{len(bad)} of {n} worlds differ, by native verdict {kinds}')
print('REDS-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
