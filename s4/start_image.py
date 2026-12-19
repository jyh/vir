#!/usr/bin/env python3
"""start_image.py: does run.c build the start state of the theorem S4D.deflate_at? (DA5 and DL1-DL8 of PREDICTIONS-S4-DEFLATE-AT.md)
  jobs JOBS                 write the 626 runs of S4 (score.py's streams, both readings, OUTMAX 2^26), one line each, for Lean and for C
  check JOBS LEAN LOG WORK  build start_image.c around run.c, run every job with the probe at H, and compare each run with Lean's
                            image (LEAN, written by S4D.startImage) and with the layout line of LOG. Exit 0 iff every run is equal.
  reds JOBS LEAN LOG WORK   the same on the first job, for eight copies of run.c with one change each; each must differ in exactly the
                            field recorded below. Exit 0 iff all do.
At most 4 runs at a time: each holds the region's 537 MB."""
import hashlib, os, platform, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
src = open(f'{here}/run.c', encoding='utf-8').read()
D = dict(re.findall(r'^#define (FLAG|HH|XX) +(0x[0-9a-fA-F]+)ull', src, flags=re.M))
FLAG, HH, XX = (int(D[k], 16) for k in ('FLAG', 'HH', 'XX'))
PROBE = (b'\x48\xb8' + FLAG.to_bytes(8, 'little') +       # mov rax, FLAG
         b'\x4c\x89\x70\x10' + b'\x48\x89\x58\x18' +      # mov [rax+16], r14 · mov [rax+24], rbx
         b'\x4c\x89\x60\x20' + b'\x48\x89\x60\x28' +      # mov [rax+32], r12 · mov [rax+40], rsp
         b'\x48\x8d\x0d' + (-33).to_bytes(4, 'little', signed=True) +   # lea rcx, [rip-33]: the probe's own first byte
         b'\x48\x89\x48\x08' +                            # mov [rax+8], rcx
         b'\x48\xb8' + XX.to_bytes(8, 'little') + b'\xff\xe0')          # mov rax, XX · jmp rax
# the change to run.c, and the field that must differ: a name, or a function of (n, OUTMAX) to a cell
X0 = lambda n, om: 2080 + n + om + 1393
RED = {
    'DL1': ('((uint64_t *)CB)[2] = ENVLO;', '((uint64_t *)CB)[2] = 0;', '[CB+16]'),
    'DL2': ('((uint64_t *)CB)[3] = STKLO;', '((uint64_t *)CB)[3] = 0;', '[CB+24]'),
    'DL3': ('((uint64_t *)CB)[3] = STKLO;', '((uint64_t *)CB)[3] = RSP0;', '[CB+24]'),
    'DL4': ('((uint64_t *)ENV0)[1] = L0;', '((uint64_t *)ENV0)[1] = L0 + (1ull << 40);', '[env0+8]'),
    'DL5': ('"r"((uint64_t)RSP0 + 8)', '"r"((uint64_t)RSP0)', 'rsp'),
    'DL6': ('12289,16385,24577}', '12289,16385,24578}', lambda n, om: X0(n, om) + 74 + 29),
    'DL7': ('195,227,258}', '195,227,259}', lambda n, om: X0(n, om) + 16 + 28),
    'DL8': ('c[2079] = X;', 'c[2079] = X; c[X - 1] = 1;', lambda n, om: X0(n, om) - 1),
}


def jobs(path):
    data = os.path.join(here, '..', 'deflate', 'corpus', 'data')
    rows = [l.rstrip('\n').split('\t') for f in ('MANIFEST.tsv', 'ADDENDUM-A1.tsv') for l in open(os.path.join(data, f))]
    with open(path, 'w') as f:
        for name, _, _, sha, _ in (r for r in rows if len(r) == 5 and r[1] in ('i', 'ii', 'iii')):
            p = os.path.abspath(os.path.join(data, 'mutations' if name.startswith(('iii-flip-', 'iii-trunc-')) else '', name + '.bin'))
            assert hashlib.sha256(open(p, 'rb').read()).hexdigest() == sha, ('input hash', name)
            for lit in '01':
                f.write(f'{name}\t{p}\t{lit}\t{1 << 26}\n')
    print('S4-START jobs', sum(1 for _ in open(path)))


def build(work, runc, tag):
    exe = f'{work}/image-{tag}'
    cc = ['cc', '-O2', '-Wall'] + (['-arch', 'x86_64'] if platform.system() == 'Darwin' else [])
    subprocess.run([*cc, f'-DRUN_C="{runc}"', f'{here}/start_image.c', '-o', exe], check=True)
    return exe


def blocks(path):
    """(name, reading) -> the text of one run: its J line, and the rest"""
    out = {}
    for t in ('\n' + open(path, encoding='utf-8').read()).split('\nJ\t')[1:]:
        head, _, rest = t.partition('\n')
        k = tuple(head.split('\t')[:2])
        assert k not in out, k
        out[k] = (head, rest.rstrip('\n'))
    return out


def run(exe, work, tag, lines):
    j, o = f'{work}/{tag}.jobs', f'{work}/{tag}.tsv'
    open(j, 'w').writelines(lines)
    r = subprocess.run([exe, f'{work}/P.bin', f'{work}/probe.bin', o, work, j], capture_output=True, text=True)
    v = [l.split('\t')[2] for l in r.stdout.splitlines()]
    assert r.returncode == 0 and v == ['EXIT0'] * len(lines), (tag, r.returncode, set(v), r.stderr[-300:])   # the probe left at X
    return blocks(o)


def differ(c, lean, L):
    """the fields of one run of C that are not Lean's"""
    (head, body), (lhead, lbody) = c, lean
    regs, words, cells = (body.split('\n', 2) + [''])[:3]
    n, om, N = map(int, lhead.split('\t')[2:])
    out = [] if head == lhead else ['sizes']
    want = {'rip': L['H'], 'r14': L['buf'], 'rbx': L['cb'], 'r12': L['env0'], 'rsp': L['rsp0'] + 8,
            '[CB+16]': L['envLo'], '[CB+24]': L['stkLo'], '[env0]': L['region'], '[env0+8]': N}
    got = [int(x) for x in regs.split('\t')[1:] + words.split('\t')[1:]]
    assert regs[0] == 'R' and words[0] == 'W' and len(got) == len(want)
    out += [k for (k, w), g in zip(want.items(), got) if w != g]
    if cells != lbody:
        a, b = (dict(l.split('\t') for l in t.split('\n') if l) for t in (cells, lbody))
        out += [int(i) for i in sorted(a.keys() | b.keys(), key=int) if a.get(i) != b.get(i)]
    return out, n, om


def main():
    if sys.argv[1] == 'jobs':
        return jobs(sys.argv[2])
    what, jobf, leanf, log, work = sys.argv[1:]
    os.makedirs(work, exist_ok=True)
    work = os.path.abspath(work)
    line, = [l for l in open(log, encoding='utf-8') if l.startswith('S4-DAT-LAYOUT ')]
    L = {k: int(v) for k, v in (f.split('=') for f in line.split()[1:])}
    open(f'{work}/probe.bin', 'wb').write(PROBE)
    open(f'{work}/P.bin', 'wb').write(b'\xcc')                        # never reached: the probe does not call the program
    J = open(jobf).readlines()
    lean = blocks(leanf)
    assert len(lean) == len(J) and set(lean) == {(l.split('\t')[0], l.split('\t')[2]) for l in J}
    if what == 'check':
        exe = build(work, f'{here}/run.c', 'run')
        K = min(4, len(J))
        with ThreadPoolExecutor(K) as ex:
            got = {k: v for part in ex.map(lambda k: run(exe, work, f'run{k}', J[k::K]), range(K)) for k, v in part.items()}
        assert set(got) == set(lean)
        bad = {k: differ(got[k], lean[k], L)[0] for k in lean}
        bad = {k: v for k, v in bad.items() if v}
        cells = sum(int(h.split('\t')[4]) for h, _ in lean.values())
        for k, v in list(bad.items())[:5]:
            print('  differs', k, v[:8])
        print(f'S4-START runs {len(lean)}, equal {len(lean) - len(bad)}; 5 registers, 4 words and {cells} cells compared, '
              f'{sum(b.count(chr(10)) + 1 for _, b in lean.values())} of them not 0')
        return 1 if bad else 0
    ok, (name, _, lit, _) = True, J[0].split('\t')
    for rid, (a, b, field) in RED.items():
        assert src.count(a) == 1, (rid, src.count(a))
        runc = f'{work}/run-{rid}.c'
        open(runc, 'w', encoding='utf-8').write(src.replace(a, b))
        got, n, om = differ(run(build(work, runc, rid), work, rid, J[:1])[name, lit], lean[name, lit], L)
        want = [field(n, om) if callable(field) else field]
        ok &= got == want
        print(rid, 'as predicted ' if got == want else 'NOT PREDICTED', 'differs in', got, 'of', name)
    print('S4-START-REDS', 'ok' if ok else 'NOT OK')
    return 0 if ok else 1


sys.exit(main())
