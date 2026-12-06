#!/usr/bin/env python3
"""memory_census.py — STATUS-vir row 782 (SURVEY-MEMORY-C): the memory shapes of every tracked .ll under brownfield/object*/,
and T's verdict on each, so the memory model for real C is designed from MEASURED shapes. No prediction, no build.

usage: python3 -I tools/memory_census.py BROWNFIELD_DIR        # the table, one row per .ll, then totals and T's verdicts
       python3 -I tools/memory_census.py --selftest            # each needle counts a planted IR text exactly; prints arm count

Each needle is a regex over one instruction line of the function body (between `define` and its closing `}`), comments
(`; …`) stripped. T is tools/llvm2s1.py at the same tree, called in TWO modes: MODES below. `layer` is the S2B pipeline's
(s2b_next_census.py:45, `layer=True, capvar=True`); `default` is T's bare default, which rejects wrapping arithmetic and
shifts the layer mode admits (a first run in default mode alone read 20 of 27 rejected, crc32_z among them: the wrong mode).
A Reject is the verdict, quoted.
LIMITS (printed with the table): the population is the 27 hand-chosen functions T was built against, so it is biased toward
what T already accepts; the upstream code they came from is read by hand in the survey, not here. Text needles over clang -O0
IR: an intrinsic spelled another way, or a shape clang emits only at -O1+, is not seen.
"""
import collections
import importlib.util
import os
import re
import subprocess
import sys

CALL = r'(?:^|= )(?:tail |musttail |notail )?call\b'
NEEDLES = [   # (key, regex over one instruction line); the order is the table's
    ('alloca.scalar', r'= alloca (?:i\d+|ptr|float|double)\b'),
    ('alloca.array', r'= alloca \['),
    ('alloca.struct', r'= alloca %(?:struct|union)\.'),
    ('load.i8', r'= load i8,'),
    ('load.wide', r'= load i(?:16|32|64),'),
    ('load.ptr', r'= load ptr,'),          # split below: .slot (from an `alloca ptr`, -O0's spill) and .mem (from data)
    ('store.i8', r'^store i8 '),
    ('store.wide', r'^store i(?:16|32|64) '),
    ('store.ptr', r'^store ptr '),         # split below the same way
    ('gep.i8', r'getelementptr (?:inbounds )?i8,'),
    ('gep.wide', r'getelementptr (?:inbounds )?i(?:16|32|64),'),
    ('gep.array', r'getelementptr (?:inbounds )?\['),
    ('gep.struct', r'getelementptr (?:inbounds )?%(?:struct|union)\.'),
    ('ptrtoint', r'\bptrtoint\b'),
    ('inttoptr', r'\binttoptr\b'),
    ('bitcast', r'\bbitcast\b'),
    ('phi.ptr', r'= phi ptr\b'),
    ('select.ptr', r'= select i1 [^,]+, ptr\b'),
    ('icmp.ptr', r'= icmp \w+ ptr\b'),
    # `call` as the OPCODE (line start, or after `= `), never a value named %call (row 783 met `add i64 %call, 2`); the
    # fortified forms (`__memset_chk` with its `llvm.objectsize`, Apple clang's default through <string.h>) are mem calls
    ('call.alloc', CALL + r'.*@(?:malloc|calloc|realloc|free)\('),
    ('call.mem', CALL + r'.*@(?:llvm\.mem(?:cpy|set|move)[\w.]*|__mem(?:cpy|set|move)_chk|mem(?:cpy|set|move)|strlen'
                        r'|llvm\.objectsize[\w.]*)\('),
    ('call.lifetime', CALL + r'.*@llvm\.lifetime\.'),
    ('call.other', CALL),   # every call; the three above are subtracted in the table
]
COMPILED = [(k, re.compile(r)) for k, r in NEEDLES]


def body_lines(text):
    """The instruction lines of the one `define … {` … `}` body, comments stripped, labels and blank lines dropped."""
    out, inside = [], False
    for ln in text.split('\n'):
        if ln.startswith('define '):
            inside = True
            continue
        if inside and ln.startswith('}'):
            break
        if inside:
            s = ln.split(';', 1)[0].strip()
            if s and not re.match(r'^[\w.$-]+:$', s):
                out.append(s)
    return out


SLOT = re.compile(r'^(%[\w.$-]+) = alloca ptr\b')
LOADP = re.compile(r'= load ptr, ptr (%[\w.$-]+)')
STOREP = re.compile(r'^store ptr [^,]+, ptr (%[\w.$-]+)')


def count(text):
    c = collections.Counter()
    lines = body_lines(text)
    slots = {m.group(1) for s in lines if (m := SLOT.match(s))}
    for s in lines:
        for k, rx in COMPILED:
            if rx.search(s):
                c[k] += 1
        for k, rx in (('load.ptr', LOADP), ('store.ptr', STOREP)):
            m = rx.search(s)
            if m:
                c[k + ('.slot' if m.group(1) in slots else '.mem')] += 1
    c['call.other'] -= c['call.alloc'] + c['call.mem'] + c['call.lifetime']
    c['instr'] = len(lines)
    return c


def load_t(bf):
    spec = importlib.util.spec_from_file_location('T', os.path.join(bf, 'tools/llvm2s1.py'))
    t = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(t)
    return t


MODES = [('layer', {'layer': True, 'capvar': True}), ('default', {})]


def verdict(t, text, kw):
    try:
        t.translate(text, **kw)
        return 'ACCEPT', ''
    except t.Reject as e:
        return 'REJECT', str(e)


SELFTEST_IR = '\n'.join([
    'define i32 @f(ptr %p, i64 %n) {',
    'entry:',
    '  %a = alloca i32, align 4            ; alloca.scalar',
    '  %b = alloca [16 x i8], align 16     ; alloca.array',
    '  %s = alloca %struct.S, align 8      ; alloca.struct',
    '  %pa = alloca ptr, align 8           ; alloca.scalar (a ptr slot)',
    '  store ptr %p, ptr %pa, align 8      ; store.ptr, .slot',
    '  %pl = load ptr, ptr %pa, align 8    ; load.ptr, .slot',
    '  %x = load i8, ptr %p, align 1       ; load.i8',
    '  %y = load i32, ptr %a, align 4      ; load.wide',
    '  %q = load ptr, ptr %s, align 8      ; load.ptr',
    '  store i8 0, ptr %p, align 1         ; store.i8',
    '  store i64 0, ptr %s, align 8        ; store.wide',
    '  store ptr %p, ptr %s, align 8       ; store.ptr',
    '  %g1 = getelementptr inbounds i8, ptr %p, i64 1',
    '  %g2 = getelementptr i32, ptr %a, i64 %n',
    '  %g3 = getelementptr inbounds [16 x i8], ptr %b, i64 0, i64 3',
    '  %g4 = getelementptr inbounds %struct.S, ptr %s, i32 0, i32 1',
    '  %i = ptrtoint ptr %p to i64',
    '  %j = inttoptr i64 %i to ptr',
    '  %k = bitcast <2 x i32> zeroinitializer to i64',
    '  br label %next',
    'next:',
    '  %ph = phi ptr [ %p, %entry ]',
    '  %se = select i1 true, ptr %p, ptr %q',
    '  %c = icmp eq ptr %p, null',
    '  %m = call ptr @malloc(i64 16)',
    '  call void @free(ptr %m)',
    '  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %p, i64 4, i1 false)',
    '  call void @llvm.lifetime.start.p0(i64 4, ptr %a)',
    '  %r = call i32 @g(ptr %p)',
    '  %os = call i64 @llvm.objectsize.i64.p0(ptr %b, i1 false, i1 true, i1 false)   ; call.mem (fortify)',
    '  %call = call ptr @__memset_chk(ptr %b, i32 0, i64 4, i64 %os)                  ; call.mem (fortify)',
    '  %add = add i64 %call.len, 2          ; NOT a call: the needle must not read a value named %call…',
    '  %use = getelementptr inbounds i8, ptr %call, i64 1   ; NOT a call either (and one more gep.i8)',
    '  ret i32 %y',
    '}',
    'declare i32 @g(ptr)',
])
SELFTEST_EXPECT = {'alloca.scalar': 2, 'alloca.array': 1, 'alloca.struct': 1, 'load.i8': 1, 'load.wide': 1, 'load.ptr': 2,
                   'load.ptr.slot': 1, 'load.ptr.mem': 1, 'store.ptr.slot': 1, 'store.ptr.mem': 1,
                   'store.i8': 1, 'store.wide': 1, 'store.ptr': 2, 'gep.i8': 2, 'gep.wide': 1, 'gep.array': 1,
                   'gep.struct': 1, 'ptrtoint': 1, 'inttoptr': 1, 'bitcast': 1, 'phi.ptr': 1, 'select.ptr': 1, 'icmp.ptr': 1,
                   'call.alloc': 2, 'call.mem': 3, 'call.lifetime': 1, 'call.other': 1,
                   'instr': 33}   # 4 alloca, 4 load, 4 store, 5 gep, 3 casts, br, phi, select, icmp, 7 calls, add, ret


def selftest():
    c = count(SELFTEST_IR)
    fails = [(k, c[k], v) for k, v in SELFTEST_EXPECT.items() if c[k] != v]
    extra = [k for k in c if k not in SELFTEST_EXPECT and c[k]]
    for k, got, want in fails:
        print(f'   FAIL {k}: counted {got}, planted {want}')
    if extra:
        print(f'   FAIL keys counted but not planted: {extra}')
    n = len(SELFTEST_EXPECT)
    print(f'   selftest: {n} needles, {len(fails) + (1 if extra else 0)} failed')
    return 1 if fails or extra else 0


def main(argv):
    if argv[1:2] == ['--selftest']:
        return selftest()
    bf = os.path.abspath(argv[1])
    t = load_t(bf)
    head = subprocess.run(['git', '-C', bf, 'rev-parse', '--short', 'HEAD'], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(['git', '-C', bf, 'status', '--porcelain', '--', 'object*', 'tools/llvm2s1.py'],
                           capture_output=True, text=True).stdout.strip()
    lls = subprocess.run(['git', '-C', bf, 'ls-files', 'object*/*.ll'], capture_output=True, text=True).stdout.split()
    keys = [k for k, _ in NEEDLES] + ['load.ptr.slot', 'load.ptr.mem', 'store.ptr.slot', 'store.ptr.mem']
    print(f'memory_census at brownfield {head} ({"DIRTY: " + dirty if dirty else "clean"}): {len(lls)} tracked .ll')
    print('file\tinstr\t' + '\t'.join(keys) + '\t' + '\t'.join(f'T {m}' for m, _ in MODES) + '\tlayer reason')
    tot, verdicts = collections.Counter(), collections.Counter()
    for f in lls:
        text = open(os.path.join(bf, f), encoding='utf-8').read()
        c = count(text)
        vs = [verdict(t, text, kw) for _, kw in MODES]
        for (m, _), (v, why) in zip(MODES, vs):
            verdicts[(m, v, why)] += 1
        tot.update(c)
        print(f'{f}\t{c["instr"]}\t' + '\t'.join(str(c[k]) for k in keys) + '\t' + '\t'.join(v for v, _ in vs)
              + f'\t{vs[0][1]}')
    print('TOTAL\t' + str(tot['instr']) + '\t' + '\t'.join(str(tot[k]) for k in keys))
    print('NONZERO in no file: ' + ', '.join(k for k in keys if tot[k] == 0))
    for (m, v, why), n in sorted(verdicts.items()):
        print(f'VERDICT T[{m}] {v}: {n}' + (f'  ({why})' if why else ''))
    print('LIMITS: the 27 functions T was built against (biased to its subset); clang -O0 text; T in the two MODES only '
          '(not the hardened flags of row 733).')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
