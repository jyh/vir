#!/usr/bin/env python3
"""start_crc.py LOG WORKDIR: does run_crc.c build the start state of the theorem crc32_x86? (PREDICTIONS-S4-CRC-START.md, STATUS-vir row 990)
Builds start_crc.c around run_crc.c and calls the probe in the program's place, on every job of crc_test.py (SCT2). Compares the registers, the
control words, the four words at env0 and the cells of the buffer and the table with the layout line and the table that CrcStart.lean printed in
LOG, and with the job. Decides the theorem's premises on each job from the job alone (SCT3). Then fourteen builds with one field wrong (SCT4):
each must differ in exactly the fields named in RED. Exit 0 iff all of it is as predicted."""
import os, platform, re, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import crc_test                                                              # noqa: E402  the jobs of PREDICTIONS-S4-CRC32.md

log, work = sys.argv[1:]
os.makedirs(work, exist_ok=True)
work = os.path.abspath(work)
src = open(f'{here}/run_crc.c', encoding='utf-8').read()
OUT = int(re.search(r'^#define OUT +(0x[0-9a-fA-F]+)ull', src, flags=re.M).group(1), 16)
PROBE = (b'\x48\xb8' + (OUT + 64).to_bytes(8, 'little') +                   # mov rax, OUT + 64
         b'\x4c\x89\x30' + b'\x48\x89\x58\x08' +                            # mov [rax], r14 · mov [rax+8], rbx
         b'\x4c\x89\x60\x10' + b'\x48\x89\x60\x18' +                        # mov [rax+16], r12 · mov [rax+24], rsp
         b'\x48\x8d\x0d' + (-32).to_bytes(4, 'little', signed=True) +       # lea rcx, [rip-32]: the probe's own first byte
         b'\x48\x89\x48\x20' + b'\xc3')                                     # mov [rax+32], rcx · ret
assert len(PROBE) == 37
IMAGE = PROBE + b'\xcc' * (64 - len(PROBE)) + bytes(16)                     # the two fields that run_crc.c patches: crc at 64, len at 72
SITES = 'crc 64 0\nlen 72 0\n'
FIELDS = ['rip', 'r14', 'rbx', 'r12', 'rsp', '[CB+16]', '[CB+24]', '[env0]', '[env0+8]', '[env0+16]', '[env0+24]']
J = crc_test.jobs()
K = next(k for k, (c, crc, b) in enumerate(J) if c == 'short ones' and crc == 0 and len(b) == 2)   # the controls' job: 25
RED = [([('W(CB + 16) = ENVLO;', 'W(CB + 16) = 0;')], ['[CB+16]'], K),
       ([('W(CB + 24) = STKLO;', 'W(CB + 24) = 0;')], ['[CB+24]'], K),
       ([('"r"(ENV0)', '"r"(ENV0 - 8)')], ['r12'], K),
       ([('"r"(RSP0 + 8)', '"r"(RSP0)')], ['rsp', '[rsp0]'], K),
       ([('"r"(BUF)', '"r"(BUF + 8)')], ['r14'], K),
       ([('"r"(CB)', '"r"(CB + 8)')], ['rbx'], K),
       ([('W(ENV0) = TAB;', 'W(ENV0) = TAB + 8;')], ['[env0]'], K),
       ([('W(ENV0 + 8) = 256;', 'W(ENV0 + 8) = 255;')], ['[env0+8]'], K),
       ([('W(ENV0 + 16) = DATA;', 'W(ENV0 + 16) = DATA + 8;')], ['[env0+16]'], K),
       ([('W(ENV0 + 24) = len ? len : 1;', 'W(ENV0 + 24) = len + 1;')], ['[env0+24]'], K),
       ([('W(DATA + 8 * i) = in[i];', 'W(DATA + 8 * i) = in[i] + (i == 0);')], ['d0'], K),
       ([('W(TAB + 8 * i) = tab[i];', 'W(TAB + 8 * i) = tab[i] + (i == 7);')], ['t7'], K),
       ([('memcpy((void *)BASE, img, np);', 'memcpy((void *)(BASE + 4096), img, np);'), ('"r"(BASE)', '"r"(BASE + 4096)')], ['rip'], K),
       ([('W(ENV0 + 24) = len ? len : 1;', 'W(ENV0 + 24) = len;')], ['[env0+24]'], 0)]
line, = [l for l in open(log, encoding='utf-8') if l.startswith('S4-CRC-START-LAYOUT ')]
L = {k: int(v) for k, v in (f.split('=') for f in line.split()[1:])}
tline, = [l for l in open(log, encoding='utf-8') if l.startswith('S4-CRC-START-TABLE ')]
n256, *TAB = map(int, tline.split()[1:])
assert n256 == len(TAB) == 256, 'the table that Lean printed'
D = L['table1'] - L['table']
assert D == L['data1'] - L['data'] == 8, 'a cell is not 8 bytes in the layout'
open(f'{work}/probe.bin', 'wb').write(IMAGE)
open(f'{work}/sites.tsv', 'w').write(SITES)
open(f'{work}/table.txt', 'w').write(' '.join(map(str, crc_test.TABLE)) + '\n')     # what the test gives the C file


def build(tag, edits):
    runc = f'{work}/run_crc-{tag}.c'
    s = src
    for a, b in edits:
        assert s.count(a) == 1, (tag, a, s.count(a))
        s = s.replace(a, b)
    open(runc, 'w', encoding='utf-8').write(s)
    exe = f'{work}/start-{tag}'
    cc = ['cc', '-O1', '-Wall'] + (['-arch', 'x86_64'] if platform.system() == 'Darwin' else [])
    subprocess.run([*cc, f'-DRUN_C="{runc}"', f'{here}/start_crc.c', '-o', exe], check=True)
    return exe


def run(exe, tag, xs):
    """for each job: the fields and cells that are not the theorem's, and the buffer's length word as measured"""
    j, o = f'{work}/{tag}.jobs', f'{work}/{tag}.states'
    with open(j, 'wb') as f:
        for _, crc, b in xs:
            f.write(struct.pack('<QQQ', crc, len(b), 0) + b)
    env = {**os.environ, 'S4_START': o, 'S4_TABLE': str(L['table']), 'S4_DATA': str(L['data']), 'S4_STRIDE': str(D)}
    r = subprocess.run([exe, f'{work}/probe.bin', f'{work}/sites.tsv', f'{work}/table.txt', j], capture_output=True, text=True, env=env)
    assert r.returncode == 0 and len(r.stdout.splitlines()) == len(xs), (tag, r.returncode, r.stderr[-300:])
    S = [l.rstrip('\n').split('\t') for l in open(o)]
    assert len(S) == len(xs), tag
    out = []
    for (_, crc, b), (head, regs, words, d, t) in zip(xs, S):
        assert head == f'{crc} {len(b)} 0', (tag, head)
        Lb = max(len(b), 1)                                             # run_crc.c: a buffer of length 0 is one cell that holds 0
        got = [int(v) for v in regs.split(' ') + words.split(' ')]
        want = [L['base'], L['buf'], L['cb'], L['env0'], L['rsp0'], L['envLo'], L['stkLo'], L['table'], 256, L['data'], Lb]
        assert len(got) == len(want) + 1
        bad = [nm for nm, g, w in zip(FIELDS, got, want) if g != w]
        if not 0 < got[-1] < 1 << 47:                                   # the word at rsp0, the return address: any canonical one
            bad.append('[rsp0]')
        d, t = [int(v) for v in d.split(' ')], [int(v) for v in t.split(' ')]
        assert len(d) == Lb and len(t) == 256, tag
        cells = list(b) if b else [0]
        out.append((bad + [f'd{i}' for i, (g, w) in enumerate(zip(d, cells)) if g != w] + [f't{i}' for i, (g, w) in enumerate(zip(t, TAB)) if g != w],
                    got[10]))
    return out


def premises(x, Lb):
    """crc32_x86's premises on the job, with Lb the buffer's region length, g and b the layout's"""
    _, crc, buf = x
    g, b = L['table'] // 8, L['data'] // 8
    rng = lambda v: -2 ** 63 <= v < 2 ** 63
    wf = Lb >= 1 and (b + Lb <= g or g + 256 <= b)                     # Store.WF: each region at least one cell, the two apart
    placed = 0 <= g and g + 256 <= 2 ** 60 and 0 <= b and b + Lb <= 2 ** 60
    return rng(crc) and rng(len(buf)) and len(buf) <= Lb and wf and placed and all(rng(v) for v in TAB) and all(v <= 255 for v in buf)


exe = build('run', [])
with ThreadPoolExecutor(3) as ex:
    parts = list(ex.map(lambda q: run(exe, f'full{q}', J[q::3]), range(3)))
    reds = list(ex.map(lambda q: run(build(f'red{q}', RED[q][0]), f'red{q}', J[RED[q][2]:RED[q][2] + 1])[0], range(len(RED))))
full = [parts[i % 3][i // 3][0] for i in range(len(J))]               # back to the jobs' order
cells = sum(max(len(b), 1) + 256 for _, _, b in J)
ok = not any(full)
print(f'S4-CRC-START SCT2 jobs {len(J)}: {sum(not b for b in full)} equal; {len(FIELDS)} fields, the word at rsp0 and {cells} cells compared',
      *[(i, b[:6]) for i, b in enumerate(full) if b][:3])
P = [premises(x, max(len(x[2]), 1)) for x in J]
print(f'S4-CRC-START SCT3 the premises on the job hold on {sum(P)} of {len(J)}')
ok &= sum(P) == len(J)
for (edits, want, k), (got, lb) in zip(RED, reds):
    pr = premises(J[k], lb)
    ok &= got == want and pr == (k != 0)
    print('S4-CRC-START SCT4', 'as predicted ' if got == want and pr == (k != 0) else 'NOT PREDICTED', f'{edits[0][1]!r}: differs in', got,
          f'on job {k}; the premises with the measured length word {lb}:', 'hold' if pr else 'fail')
print('S4-CRC-START-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
