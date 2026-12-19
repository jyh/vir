#!/usr/bin/env python3
"""start_router.py LOG WORKDIR: does run_router.c build the start state of the theorem S4At.router_at? (PREDICTIONS-S4-ROUTER-START.md)
Builds start_router.c around run_router.c and calls the probe in the router's place: on every world of out/worlds.tsv and out/worlds-2.tsv
at full room (RS2), and on the five worlds of the room run at each of its rooms (RS3). Compares the registers, the control words and the 87
cells with the layout line that RouterAt.lean printed in LOG and with the world. Then nine builds with one field wrong, on one world:
each must differ in exactly the fields named in RED (RS4). Exit 0 iff all of it is as predicted."""
import os, platform, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
log, work = sys.argv[1:]
os.makedirs(work, exist_ok=True)
OUT = int(re.search(r'^#define OUT +(0x[0-9a-fA-F]+)ull', open(f'{here}/run_router.c', encoding='utf-8').read(), flags=re.M).group(1), 16)
PROBE = (b'\x48\xb8' + (OUT + 64).to_bytes(8, 'little') +                   # mov rax, OUT + 64
         b'\x4c\x89\x30' + b'\x48\x89\x58\x08' +                            # mov [rax], r14 · mov [rax+8], rbx
         b'\x4c\x89\x60\x10' + b'\x48\x89\x60\x18' +                        # mov [rax+16], r12 · mov [rax+24], rsp
         b'\x48\x8d\x0d' + (-32).to_bytes(4, 'little', signed=True) +       # lea rcx, [rip-32]: the probe's own first byte
         b'\x48\x89\x48\x20' + b'\xc3')                                     # mov [rax+32], rcx · ret
FIELDS = ['rip', 'r14', 'rbx', 'r12', 'rsp', '[CB+16]', '[CB+24]', '[env0]', '[env0+8]']
RED = [('AT_ENVLO=0', ['[CB+16]']), ('AT_STKLO=0', ['[CB+24]']), ('AT_R12=(ENV0-8)', ['r12']), ('AT_RSP=RSP0', ['rsp', '[rsp0]']),
       ('AT_R14=(BUF+8)', ['r14']), ('AT_RBX=(CB+8)', ['rbx']), ('AT_CAPBASE=(REGION+8)', ['[env0]']), ('AT_CAPLEN=86', ['[env0+8]']),
       ('AT_CAPLEN=88', ['[env0+8]'])]
FIVE = ['w-trunc', 'w-magic', 'w-acl', 'w-rate', 'a-23-1-1']                # score_router.py's room run
line, = [l for l in open(log, encoding='utf-8') if l.startswith('S4-AT-LAYOUT ')]
L = {k: int(v) for k, v in (f.split('=') for f in line.split()[1:])}
open(f'{work}/probe.bin', 'wb').write(PROBE)


def build(tag, *d):
    exe = f'{work}/start-{tag}'
    cc = ['cc', '-O1', '-Wall'] + (['-arch', 'x86_64'] if platform.system() == 'Darwin' else [])
    subprocess.run([*cc, f'-DRUN_C="{here}/run_router.c"', *[f'-D{x}' for x in d], f'{here}/start_router.c', '-o', exe], check=True)
    return exe


def run(exe, tag, rows, er=65520, sr=65528):
    """for each world: the fields that are not the theorem's"""
    w, o = f'{work}/{tag}.worlds', f'{work}/{tag}.states'
    open(w, 'w').writelines(rows)
    r = subprocess.run([exe, f'{work}/probe.bin', w, str(er), str(sr)], capture_output=True, text=True, env={**os.environ, 'S4_START': o})
    assert r.returncode == 0 and len(r.stdout.splitlines()) == len(rows), (tag, r.returncode, r.stderr[-300:])
    S = [l.rstrip('\n').split('\t') for l in open(o)]
    assert [s[0] for s in S] == [x.split('\t')[0] for x in rows], tag
    want = [L['base'], L['buf'], L['cb'], L['env0'], L['rsp0'], L['env0'] - er, L['rsp0'] - sr, L['region'], L['cells']]
    out = []
    for x, (_, regs, words, cells) in zip(rows, S):
        got = [int(v) for v in regs.split(' ') + words.split(' ')]
        assert len(got) == len(want) + 1
        bad = [f for f, g, v in zip(FIELDS, got, want) if g != v]
        if not 0 < got[-1] < 1 << 47:                       # the return address: any canonical one
            bad.append('[rsp0]')
        a, b = cells.split(' '), x.rstrip('\n').split('\t')[2].split(' ')
        assert len(a) == len(b) == L['cells']
        out.append(bad + [i for i, (u, v) in enumerate(zip(a, b)) if int(u) != int(v)])
    return out


assert (L['envLo'], L['stkLo']) == (L['env0'] - 65520, L['rsp0'] - 65528)
W = [l for f in ('worlds.tsv', 'worlds-2.tsv') for l in open(f'{here}/out/{f}')]
exe, five = build('run'), [x for n in FIVE for x in W if x.split('\t')[0] == n]
rooms = [(e, 65528) for e in range(0, 289, 8)] + [(65520, s) for s in range(16, 65, 8)]
with ThreadPoolExecutor(3) as ex:
    full = [b for part in ex.map(lambda k: run(exe, f'full{k}', W[k::3]), range(3)) for b in part]
    room = [b for part in ex.map(lambda r: run(exe, f'room-{r[0]}-{r[1]}', five, *r), rooms) for b in part]
    reds = list(ex.map(lambda k: run(build(f'red{k}', RED[k][0]), f'red{k}', five[-1:])[0], range(len(RED))))
ok = not any(full) and not any(room)
print(f'S4-START-ROUTER full room: {sum(not b for b in full)} of {len(full)} worlds equal; rooms: {sum(not b for b in room)} of {len(room)} runs equal; '
      f'{len(FIELDS) + 1} fields and {L["cells"]} cells each', *[b for b in full + room if b][:3])
for (d, want), got in zip(RED, reds):
    ok &= got == want
    print('RS4', 'as predicted ' if got == want else 'NOT PREDICTED', f'{d}: differs in', got)
print('S4-START-ROUTER-END', 'ok' if ok else 'NOT OK')
sys.exit(0 if ok else 1)
