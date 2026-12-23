#!/usr/bin/env python3
"""start_sudo.py LOG WORKDIR: does run_sudo.c build the start state of the theorems unesc_x86, unesc_x86j_out and unesc_p1_x86_value?
(PREDICTIONS-S4-SUDO-START.md, STATUS-vir row 990)
Builds start_sudo.c around run_sudo.c and calls the probe in the program's place, on every input of sudo_test.py (SST2). Compares the registers,
the control words, the four words at env0 and the cells of the two regions with the layout line that SudoStart.lean printed in LOG and with the
input. Decides the theorems' premises on each input from the input alone (SST3). Then thirteen builds with one field wrong, on the input V1:
each must differ in exactly the fields named in RED (SST4). Exit 0 iff all of it is as predicted."""
import os, platform, re, struct, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import sudo_test                                                             # noqa: E402  the inputs of PREDICTIONS-S4-SUDO.md

log, work = sys.argv[1:]
os.makedirs(work, exist_ok=True)
work = os.path.abspath(work)
src = open(f'{here}/run_sudo.c', encoding='utf-8').read()
OUT = int(re.search(r'^#define OUT +(0x[0-9a-fA-F]+)ull', src, flags=re.M).group(1), 16)
PROBE = (b'\x48\xb8' + (OUT + 64).to_bytes(8, 'little') +                   # mov rax, OUT + 64
         b'\x4c\x89\x30' + b'\x48\x89\x58\x08' +                            # mov [rax], r14 · mov [rax+8], rbx
         b'\x4c\x89\x60\x10' + b'\x48\x89\x60\x18' +                        # mov [rax+16], r12 · mov [rax+24], rsp
         b'\x48\x8d\x0d' + (-32).to_bytes(4, 'little', signed=True) +       # lea rcx, [rip-32]: the probe's own first byte
         b'\x48\x89\x48\x20' + b'\xc3')                                     # mov [rax+32], rcx · ret
assert len(PROBE) == 37
IMAGE = PROBE + b'\xcc' * (64 - len(PROBE)) + bytes(16)                     # the two fields that run_sudo.c patches: size at 64, k at 72
SITES = 'size 64 0\nk 72 0\n'
FIELDS = ['rip', 'r14', 'rbx', 'r12', 'rsp', '[CB+16]', '[CB+24]', '[env0]', '[env0+8]', '[env0+16]', '[env0+24]']
RED = [([('W(CB + 16) = ENVLO;', 'W(CB + 16) = 0;')], ['[CB+16]']),
       ([('W(CB + 24) = STKLO;', 'W(CB + 24) = 0;')], ['[CB+24]']),
       ([('"r"(ENV0)', '"r"(ENV0 - 8)')], ['r12']),
       ([('"r"(RSP0 + 8)', '"r"(RSP0)')], ['rsp', '[rsp0]']),
       ([('"r"(BUF)', '"r"(BUF + 8)')], ['r14']),
       ([('"r"(CB)', '"r"(CB + 8)')], ['rbx']),
       ([('W(ENV0) = ARGS;', 'W(ENV0) = ARGS + 8;')], ['[env0]']),
       ([('W(ENV0 + 8) = n;', 'W(ENV0 + 8) = n - 1;')], ['[env0+8]']),
       ([('W(ENV0 + 16) = USER;', 'W(ENV0 + 16) = USER + 8;')], ['[env0+16]']),
       ([('W(ENV0 + 24) = size;', 'W(ENV0 + 24) = size + 1;')], ['[env0+24]']),
       ([('j < (int)n ? in[j] : 0;', 'j < (int)n ? in[j] + (j == 0) : 0;')], ['a0']),
       ([('j < (int)size ? 0 : PAT;', 'j < (int)size ? (uint64_t)(j == 0) : PAT;')], ['u0']),
       ([('memcpy((void *)BASE, img, np);', 'memcpy((void *)(BASE + 4096), img, np);'), ('"r"(BASE)', '"r"(BASE + 4096)')], ['rip'])]
line, = [l for l in open(log, encoding='utf-8') if l.startswith('S4-SUDO-START-LAYOUT ')]
L = {k: int(v) for k, v in (f.split('=') for f in line.split()[1:])}
D = L['args1'] - L['args']
assert D == L['user1'] - L['user'] == 8, 'a cell is not 8 bytes in the layout'
open(f'{work}/probe.bin', 'wb').write(IMAGE)
open(f'{work}/sites.tsv', 'w').write(SITES)
I = sudo_test.inputs()
names, X = list(I), list(I.values())


def build(tag, edits):
    runc = f'{work}/run_sudo-{tag}.c'
    s = src
    for a, b in edits:
        assert s.count(a) == 1, (tag, a, s.count(a))
        s = s.replace(a, b)
    open(runc, 'w', encoding='utf-8').write(s)
    exe = f'{work}/start-{tag}'
    cc = ['cc', '-O1', '-Wall'] + (['-arch', 'x86_64'] if platform.system() == 'Darwin' else [])
    subprocess.run([*cc, f'-DRUN_C="{runc}"', f'{here}/start_sudo.c', '-o', exe], check=True)
    return exe


def run(exe, tag, xs):
    """for each input: the fields and cells that are not the theorems'"""
    j, o = f'{work}/{tag}.jobs', f'{work}/{tag}.states'
    with open(j, 'wb') as f:
        for size, k, m in xs:
            f.write(struct.pack('<QQQ', size, k, len(m)) + m)
    env = {**os.environ, 'S4_START': o, 'S4_ARGS': str(L['args']), 'S4_USER': str(L['user']), 'S4_STRIDE': str(D)}
    r = subprocess.run([exe, f'{work}/probe.bin', f'{work}/sites.tsv', j], capture_output=True, text=True, env=env)
    assert r.returncode == 0 and len(r.stdout.splitlines()) == len(xs), (tag, r.returncode, r.stderr[-300:])
    S = [l.rstrip('\n').split('\t') for l in open(o)]
    assert len(S) == len(xs), tag
    out = []
    for (size, k, m), (head, regs, words, a, u) in zip(xs, S):
        assert head == f'{size} {k} {len(m)}', (tag, head)
        got = [int(v) for v in regs.split(' ') + words.split(' ')]
        want = [L['base'], L['buf'], L['cb'], L['env0'], L['rsp0'], L['envLo'], L['stkLo'], L['args'], len(m), L['user'], size]
        assert len(got) == len(want) + 1
        bad = [nm for nm, g, w in zip(FIELDS, got, want) if g != w]
        if not 0 < got[-1] < 1 << 47:                                   # the word at rsp0, the return address: any canonical one
            bad.append('[rsp0]')
        a = [int(v) for v in a.split(' ')] if a else []
        u = [int(v) for v in u.split(' ')] if u else []
        assert len(a) == len(m) and len(u) == size, tag
        out.append(bad + [f'a{i}' for i, (g, w) in enumerate(zip(a, m)) if g != w] + [f'u{i}' for i, g in enumerate(u) if g != 0])
    return out


def premises(x):
    """the theorems' premises on the input, with Lf = n and Lu = size (the words the C file passes), fr and ua the layout's"""
    size, k, m = x
    n, fr, ua = len(m), L['args'] // 8, L['user'] // 8
    zs = [i for i, b in enumerate(m) if b == 0][:k]
    rng = lambda v: -2 ** 63 <= v < 2 ** 63
    seg = k >= 1 and len(zs) == k and all(z < n for z in zs)            # k zero-ended arguments in the n bytes, zs ≠ []
    wf = n >= 1 and size >= 1 and (fr + n <= ua or ua + size <= fr)    # Store.WF: each region at least one cell, the two apart
    placed = 0 <= fr and fr + n <= 2 ** 60 and 0 <= ua and ua + size <= 2 ** 60
    return seg and all(b <= 255 for b in m) and rng(size) and rng(k) and wf and placed


exe = build('run', [])
with ThreadPoolExecutor(3) as ex:
    parts = list(ex.map(lambda q: run(exe, f'full{q}', X[q::3]), range(3)))
    reds = list(ex.map(lambda q: run(build(f'red{q}', RED[q][0]), f'red{q}', X[:1])[0], range(len(RED))))
full = [parts[i % 3][i // 3] for i in range(len(X))]                    # back to the inputs' order
cells = sum(len(m) + size for size, _, m in X)
ok = not any(full)
print(f'S4-SUDO-START SST2 inputs {len(X)}: {sum(not b for b in full)} equal; {len(FIELDS)} fields, the word at rsp0 and {cells} cells compared',
      *[(names[i], b[:6]) for i, b in enumerate(full) if b][:3])
P = [premises(x) for x in X]
no = [names[i] for i in range(len(X)) if not P[i]]
sz0 = [names[i] for i in range(len(X)) if X[i][0] == 0]
print(f'S4-SUDO-START SST3 the premises on the input hold on {sum(P)} of {len(X)}; they fail on {len(no)}, of which {len(set(no) & set(sz0))} have size 0 '
      f'(inputs with size 0: {len(sz0)})')
ok &= sum(P) == 974 and set(no) == set(sz0) and len(sz0) == 29
for (edits, want), got in zip(RED, reds):
    ok &= got == want
    print('S4-SUDO-START SST4', 'as predicted ' if got == want else 'NOT PREDICTED', f'{edits[0][1]!r}: differs in', got, 'on', names[0])
print('S4-SUDO-START-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
