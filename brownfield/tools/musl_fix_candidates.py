#!/usr/bin/env python3
"""musl_fix_candidates.py — STATUS-vir row 861 (DESIGN-MUSL-AGENT-FIX): AGENT-WRITTEN fixes for musl CVE-2014-3484 SMALLER than
upstream's v1.1.2, measured before one is chosen. Each candidate is a patch to v1.1.1 (object-MUSL/dn_expand.c, under D1), applied
by exact replacement (each `old` must occur ONCE, refused otherwise). Upstream's fix (object-MUSL/dn_expand_fixed.c) makes three
changes: (1) the room test reads the room LEFT (`j>dend-dest`), (2) the clamp 256 -> 254, (3) an iteration counter. The
candidates keep the clamp and combine one room change with one loop guard; three single-change candidates are CONTROLS, each
predicted to leave one of the two bugs open.

usage (from brownfield/):
  python3 -I tools/musl_fix_candidates.py --predict OUTDIR              the MODEL only (no compiler, no T): the pin's numbers
  python3 -I tools/musl_fix_candidates.py --census OUTDIR [--mutant noroom] [--only ID,ID]
  python3 -I tools/musl_fix_candidates.py --model-checks OUTDIR         (MODEL only, added after the census: M2's step bound
                                                                         and its one change off the bugs; `model_checks`)
OUTDIR must not exist (outside the tree). --census builds each candidate natively (clang -O0 -g + ASan, linked with
object-MUSL/dn_native.c, as dn_census.py builds) and translates its .O0.ll by T in the stage-0a HARDENED mode (dn_t_agree.py's
--hardened --live-load: cut_planner EXTRA cares_whole_j's flags + one-region base:end,src, ptr-eq, int-phi, live-load).

Population: object-MUSL/dn_census.py's 611 cases (TARGETED + POPULATION seed 834), IMPORTED, then this tool's EXTRA shapes
(loops and pointer directions the population may not hold). Per candidate and per case, three outcomes:
  model   this file's `model` (the C read as a function, every write checked against dest's block);
  native  dn_census.run on the candidate's binary (RET r + dest / ASAN at block+offset / HANG);
  T       dn_t_agree.t_outcome on the candidate's term, matched to native by dn_t_agree.agree.
Reported: the diff's -/+ lines; native FAULT and HANG counts; the relation to p2 (v1.1.2) and to p1 (v1.1.1) as a caller sees it
(EQ = the same return, and the same dest bytes when it is >= 0; REFUSES = -1 where the reference returns; ACCEPTS = returns where
the reference gives -1; DIFF = both return, differently; FAULT; HANG), keyed by the case's dn_census class (p1 vs p2);
model-vs-native mismatches; T intake and T-vs-native disagreements. rc 1 on any mismatch, disagreement or OTHER.

--predict also runs the CONTROLS the pin needs: (K1) the model's p1 and p2 reproduce object-MUSL/dn-census.out line for line
(dn_census's own show/classify/print format); (K2) the model's p2 equals tools/dn_spec.py's `spec` on every case.
--mutant noroom (census only) builds every candidate WITHOUT its room line while the model keeps it: native must mismatch the
model exactly where the model's two versions differ (the count is printed by --predict as `noroom-sensitive`).
LIMITS: the census population (lengths 1..12 over a 10-byte palette) and EXTRA only; space >= 0 (the native driver's); the clamp
is v1.1.1's 256 in every candidate, so dn_census's CLAMP class is ACCEPTS against p2 by construction (see DESIGN-MUSL-AGENT-FIX).
"""
import difflib
import hashlib
import importlib.util
import os
import random
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
OBJ = os.path.join(ROOT, 'object-MUSL')

ROOM_OLD = '\t\t\tif (j>=end-p || j>space) return -1;\n'
ROOM = (ROOM_OLD, ROOM_OLD + '\t\t\tspace -= j;\n')
COUNTER = [('\tint len = -1, j;\n', '\tint len = -1, i, j;\n'),
           ('\tfor (;;) {\n', '\tfor (i=0; i < end-base; i+=2) {\n'),
           ('\t\t}\n\t}\n}\n', '\t\t}\n\t}\n\treturn -1;\n}\n')]
SELF = [('\t\t\tif (j >= end-base) return -1;\n', '\t\t\tif (j >= p-base) return -1;\n')]
BARRIER = [('\tconst unsigned char *p = src;\n', '\tconst unsigned char *p = src, *lim = src;\n'),
           ('\t\t\tif (j >= end-base) return -1;\n\t\t\tp = base+j;\n',
            '\t\t\tif (j >= lim-base) return -1;\n\t\t\tp = lim = base+j;\n')]

# (id, features for the model, edits, its one-sentence reason). Features: room static|shrink, ptr end|self|barrier,
# loop none|counter, clamp 256|254.
P1 = dict(room='static', ptr='end', loop='none', clamp=256)
P2 = dict(room='shrink', ptr='end', loop='counter', clamp=254)
CANDIDATES = [
    ('M1', dict(P1, room='shrink', loop='counter'), [ROOM] + COUNTER,
     'the room shrinks as dest fills, and the walk stops after (end - base) / 2 steps (upstream\'s counter, without its clamp)'),
    ('M2', dict(P1, room='shrink', ptr='self'), [ROOM] + SELF,
     'the room shrinks as dest fills, and a pointer must point before itself, so a cycle must copy a label each turn and the '
     'room runs out'),
    ('M3', dict(P1, room='shrink', ptr='barrier'), [ROOM] + BARRIER,
     'the room shrinks as dest fills, and each pointer must point before the one followed last (before src for the first)'),
    ('K-room', dict(P1, room='shrink'), [ROOM],
     'CONTROL: the room alone (a cycle of pointers only, with no label, still never stops)'),
    ('K-barrier', dict(P1, ptr='barrier'), BARRIER,
     'CONTROL: the barrier alone (labels still write past dest)'),
    ('K-self', dict(P1, ptr='self'), SELF,
     'CONTROL: backward pointers alone (the bank\'s note: [1,\'a\',192,0] loops through a label; labels write past dest)'),
]

EXTRA = [
    ('X1 label loop: "a" then a pointer back to it', [1, 0x61, 0xC0, 0x00], 0, 10),
    ('X2 pointer cycle: 0 -> 2 -> 0, no label', [0xC0, 0x02, 0xC0, 0x00], 0, 10),
    ('X3 two backward pointers then "a"', [1, 0x61, 0, 0xC0, 0x00, 0xC0, 0x03], 5, 10),
    ('X4 a forward pointer to "a"', [0xC0, 0x02, 1, 0x61, 0], 0, 10),
    ('X5 a pointer back INTO its own name, to a 0', [2, 1, 0, 0xC0, 0x02], 0, 10),
]

HANG_STEPS = 100000


def hexs(cells):
    return ','.join('%02x' % c for c in cells)


def model(f, msg, src, space):
    """The candidate read as a function of the case: ('RET', r, dest) | ('ASAN', kind, 'WRITE', 'DEST', off) | ('HANG',),
    in dn_census.run's shapes. Reads are asserted in range (each version's own checks keep them there)."""
    end, cap = len(msg), max(space, 0)
    dest = [0xAA] * cap
    room = f['clamp'] if space > f['clamp'] else space
    st = {'d': 0}

    def rd(q):
        assert 0 <= q < end, ('read out of range', q)
        return msg[q]

    def wr(x):
        if st['d'] >= cap:
            assert cap > 0, 'a write into the poisoned 0-byte block'
            return ('ASAN', 'heap-buffer-overflow', 'WRITE', 'DEST', st['d'])
        dest[st['d']] = x
        st['d'] += 1
        return None
    p, ln, lim, i = src, -1, src, 0
    if p == end or rd(p) == 0:
        return ('RET', -1, hexs(dest))
    for _ in range(HANG_STEPS):
        if f['loop'] == 'counter':
            if not i < end:
                return ('RET', -1, hexs(dest))
            i += 2
        b = rd(p)
        if b & 0xC0:
            if p + 1 == end:
                return ('RET', -1, hexs(dest))
            j = ((b & 0x3F) << 8) | rd(p + 1)
            if ln < 0:
                ln = p + 2 - src
            if j >= {'end': end, 'self': p, 'barrier': lim}[f['ptr']]:
                return ('RET', -1, hexs(dest))
            p = lim = j
        elif b:
            j = b + 1
            if j >= end - p or j > room:
                return ('RET', -1, hexs(dest))
            if f['room'] == 'shrink':
                room -= j
            for _k in range(b):
                p += 1
                e = wr(rd(p))
                if e:
                    return e
            p += 1
            e = wr(46 if rd(p) else 0)
            if e:
                return e
        else:
            if ln < 0:
                ln = p + 1 - src
            return ('RET', ln, hexs(dest))
    return ('HANG',)


def load(path, name, argv=None):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def relation(o, ref):
    if o[0] == 'ASAN':
        return 'FAULT'
    if o[0] != 'RET':
        return o[0]
    if ref[0] != 'RET':
        return 'RET%s/%s' % ('-1' if o[1] < 0 else '>=0', ref[0])
    if o[1] < 0 and ref[1] < 0:
        return 'EQ'
    if o[1] < 0:
        return 'REFUSES'
    if ref[1] < 0:
        return 'ACCEPTS'
    return 'EQ' if o[1:] == ref[1:] else 'DIFF'


def tally(d, k):
    d[k] = d.get(k, 0) + 1


def fmt(d):
    return ', '.join('%s %d' % (k if isinstance(k, str) else '/'.join(k), v) for k, v in sorted(d.items()))


def patched(cid, edits, drop_room=False):
    s = open(os.path.join(OBJ, 'dn_expand.c'), encoding='utf-8').read()
    for old, new in edits:
        if drop_room and (old, new) == ROOM:
            continue
        if s.count(old) != 1:
            raise SystemExit('%s: REFUSED, %r occurs %d times in dn_expand.c' % (cid, old, s.count(old)))
        s = s.replace(old, new, 1)
    return s


def diff_counts(s):
    base = open(os.path.join(OBJ, 'dn_expand.c'), encoding='utf-8').read()
    df = ''.join(difflib.unified_diff(base.splitlines(True), s.splitlines(True), 'a/dn_expand.c', 'b/dn_expand.c'))
    plus = sum(1 for l in df.split('\n') if l.startswith('+') and not l.startswith('+++'))
    minus = sum(1 for l in df.split('\n') if l.startswith('-') and not l.startswith('---'))
    return df, minus, plus


def cases(dnc):
    return list(dnc.TARGETED) + dnc.population() + EXTRA


def census_class(dnc, msg, src, space):
    return dnc.classify(model(P1, msg, src, space), model(P2, msg, src, space), space)


def control_k1(dnc):
    """dn-census.out rendered from the model (v1 = P1, v2 = P2) in dn_census.main's own format, compared line for line."""
    lines = ['dn_census: v1 = v1.1.1 (dn_expand.c), v2 = v1.1.2 (dn_expand_fixed.c)']
    for part, cs in (('TARGETED', list(dnc.TARGETED)), ('POPULATION', dnc.population())):
        counts = {}
        for name, msg, src, space in cs:
            a, b = model(P1, msg, src, space), model(P2, msg, src, space)
            c = dnc.classify(a, b, space)
            tally(counts, c)
            if part == 'TARGETED' or c != 'AGREE':
                lines.append('  %-46s src=%-3d space=%-3d v1: %-34s v2: %-26s %s' % (name[:46], src, space, dnc.show(a),
                                                                                     dnc.show(b), c))
        lines.append('%s: %d cases; %s' % (part, len(cs), ' · '.join('%s %d' % kv for kv in sorted(counts.items()))))
    lines.append('dn_census: UNEXPLAINED or OTHER: 0')
    rec = open(os.path.join(OBJ, 'dn-census.out'), encoding='utf-8').read().rstrip('\n').split('\n')
    bad = sum(1 for a, b in zip(lines, rec) if a != b) + abs(len(lines) - len(rec))
    print('K1 (model p1/p2 vs object-MUSL/dn-census.out): %d of %d lines equal; %s' % (
        sum(1 for a, b in zip(lines, rec) if a == b), len(rec), 'REPRODUCED' if not bad else 'DIFFERS on %d' % bad))
    return bad


def control_k2(dnc):
    ds = load(os.path.join(HERE, 'dn_spec.py'), 'dn_spec')
    bad = 0
    cs = cases(dnc)
    for name, msg, src, space in cs:
        r, w = ds.spec(msg, len(msg), src, space)
        if model(P2, msg, src, space) != ds.as_native(r, w, space):
            bad += 1
            print('  K2 DIFFERS %s' % name)
    print('K2 (model p2 vs tools/dn_spec.py spec): %d of %d cases differ' % (bad, len(cs)))
    return bad


def predict(dnc, out):
    bad = control_k1(dnc) + control_k2(dnc)
    cs = cases(dnc)
    print('population: dn_census %d + EXTRA %d = %d cases' % (len(cs) - len(EXTRA), len(EXTRA), len(cs)))
    rows = [('p1', P1, None, 'v1.1.1, the control'), ('p2', P2, None, 'v1.1.2 (upstream), the control')]
    rows += [(cid, f, ed, why) for cid, f, ed, why in CANDIDATES]
    for cid, f, edits, why in rows:
        print('== %s: %s' % (cid, why))
        if edits is not None:
            s = patched(cid, edits)
            df, minus, plus = diff_counts(s)
            os.makedirs(os.path.join(out, cid))
            with open(os.path.join(out, cid, 'dn_expand.diff'), 'x', encoding='utf-8') as fh:
                fh.write(df)
            print('  diff: -%d +%d lines' % (minus, plus))
        else:
            s = open(os.path.join(OBJ, 'dn_expand.c' if cid == 'p1' else 'dn_expand_fixed.c'), encoding='utf-8').read()
            _, minus, plus = diff_counts(s)
            print('  diff: -%d +%d lines' % (minus, plus))
        kinds, r2, r1, sens = {}, {}, {}, 0
        for name, msg, src, space in cs:
            o = model(f, msg, src, space)
            tally(kinds, o[0] if o[0] != 'RET' else ('RET>=0' if o[1] >= 0 else 'RET-1'))
            cl = census_class(dnc, msg, src, space) if not name.startswith('X') else name.split()[0]
            tally(r2, (cl, relation(o, model(P2, msg, src, space))))
            tally(r1, (cl, relation(o, model(P1, msg, src, space))))
            if edits is not None and ROOM in edits:
                sens += o != model(dict(f, room='static'), msg, src, space)
        print('  model outcomes: %s' % fmt(kinds))
        print('  vs p2: %s' % fmt(r2))
        print('  vs p1: %s' % fmt(r1))
        if edits is not None and ROOM in edits:
            print('  noroom-sensitive: %d' % sens)
    return bad


def step_bound(src, space):
    """M2's measure p + 2*room starts at most src + 2*cap and falls by >= 1 each iteration that does not return: a pointer
    moves p strictly back, a label moves p forward by j and spends 2*j of the doubled room."""
    return src + 2 * max(min(space, 256), 0) + 1


def p1_follows_forward(msg, src, space):
    """Does v1.1.1's walk (called only where it RETURNS) follow a pointer whose target is not before itself?"""
    end, room, p = len(msg), (256 if space > 256 else space), src
    if p == end or msg[p] == 0:
        return False
    for _ in range(HANG_STEPS):
        b = msg[p]
        if b & 0xC0:
            if p + 1 == end:
                return False
            j = ((b & 0x3F) << 8) | msg[p + 1]
            if j >= end:
                return False
            if j >= p:
                return True
            p = j
        elif b:
            if b + 1 >= end - p or b + 1 > room:
                return False
            p += b + 1
        else:
            return False
    raise AssertionError('v1.1.1 did not end')


def random_pop(n, seed):
    rng = random.Random(seed)
    pal = [0x00, 0x01, 0x02, 0x03, 0x05, 0x3F, 0x61, 0x62, 0xC0, 0x40, 0x80, 0xFF]
    out = []
    for i in range(n):
        ln = rng.randint(1, 48)
        msg = [rng.choice(pal) for _ in range(ln)]
        out.append(('R%d' % i, msg, rng.randint(0, ln), rng.choice([0, 1, 2, 4, 8, 16, 64, 255, 256, 300, 1000])))
    return out


def model_checks(dnc):
    """MODEL ONLY (no native, no T): (B) M2 ends within step_bound on every case (a HANG at that cap falsifies it; control
    K-room must exceed it); (W) where v1.1.1 returns, each candidate's relation to it split by whether v1.1.1 followed a
    forward pointer (the claim for M2: every `back` case is EQ)."""
    global HANG_STEPS
    keep = HANG_STEPS
    F = {c[0]: c[1] for c in CANDIDATES}
    for label, cs in (('census+EXTRA', cases(dnc)), ('random 200000 (seed 861, lengths 1..48)', random_pop(200000, 861))):
        for cid in ('M2', 'K-room'):
            hang = fault = 0
            for _n, msg, src, space in cs:
                HANG_STEPS = step_bound(src, space)
                o = model(F[cid], msg, src, space)
                hang += o[0] == 'HANG'
                fault += o[0] == 'ASAN'
            HANG_STEPS = keep
            print('B %s %s: past the step bound %d, ASAN %d, of %d' % (label, cid, hang, fault, len(cs)))
        for cid in ('M1', 'M2', 'M3'):
            t = {}
            for _n, msg, src, space in cs:
                a = model(P1, msg, src, space)
                if a[0] != 'RET':
                    continue
                tally(t, ('FWD' if p1_follows_forward(msg, src, space) else 'back', relation(model(F[cid], msg, src, space), a)))
            print('W %s %s vs p1 where p1 returns: %s' % (label, cid, fmt(t)))
    return 0


def build(dnc, d, cid, src_text):
    with open(os.path.join(d, 'cand.c'), 'x', encoding='utf-8') as fh:
        fh.write(src_text)
    cc = ['clang', '-O0', '-g', '-fsanitize=address', '-fno-omit-frame-pointer']
    subprocess.run(cc + ['-D__dn_expand=dn_v1', '-c', os.path.join(d, 'cand.c'), '-o', os.path.join(d, 'v1.o')], check=True)
    subprocess.run(cc + ['-D__dn_expand=dn_v2', '-c', os.path.join(OBJ, 'dn_expand_fixed.c'), '-o', os.path.join(d, 'v2.o')],
                   check=True)
    subprocess.run(cc + ['-o', os.path.join(d, 'dn_native'), os.path.join(OBJ, 'dn_native.c'), os.path.join(d, 'v1.o'),
                         os.path.join(d, 'v2.o')], check=True)
    ll = os.path.join(d, 'cand.O0.ll')
    r = subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                        '-fdebug-prefix-map=%s=.' % d, '-o', ll, 'cand.c'], capture_output=True, text=True, cwd=d)
    return ll if r.returncode == 0 else None


def census(dnc, out, mutant, only):
    dta = load(os.path.join(OBJ, 'dn_t_agree.py'), 'dn_t_agree')
    T = load(os.path.join(HERE, 'llvm2s1.py'), 'T')
    cp = load(os.path.join(HERE, 'cut_planner.py'), 'cut_planner')
    hard = [p for p in cp.EXTRA if p[0] == 'cares_whole_j'][0][2]
    mode = dict(dict(layer=True, nodefault=True, capvar=True), **hard)
    print('T: tools/llvm2s1.py sha256/16 %s; mode {%s} + one-region base:end,src, ptr-eq, int-phi, live-load; fuel %d' % (
        hashlib.sha256(open(os.path.join(HERE, 'llvm2s1.py'), 'rb').read()).hexdigest()[:16],
        ', '.join(k for k, v in mode.items() if v), dta.FUEL))
    cs = cases(dnc)
    print('population: dn_census %d + EXTRA %d = %d cases%s' % (len(cs) - len(EXTRA), len(EXTRA), len(cs),
                                                                '; MUTANT noroom (native without the room line)' if mutant else ''))
    rows = [('p1', P1, None), ('p2', P2, None)] + [(cid, f, ed) for cid, f, ed, _ in CANDIDATES]
    bad = 0
    for cid, f, edits in rows:
        if only and cid not in only:
            continue
        if mutant and edits is None:
            continue
        print('== %s' % cid)
        d = os.path.join(out, cid)
        os.makedirs(d)
        if edits is None:
            s = open(os.path.join(OBJ, 'dn_expand.c' if cid == 'p1' else 'dn_expand_fixed.c'), encoding='utf-8').read()
        else:
            s = patched(cid, edits, drop_room=mutant)
        ll = build(dnc, d, cid, s)
        dnc.B = d
        nat = [dnc.run('v1', msg, src, space) for _n, msg, src, space in cs]
        kinds, r2, mm = {}, {}, 0
        for (name, msg, src, space), o in zip(cs, nat):
            tally(kinds, o[0] if o[0] != 'RET' else ('RET>=0' if o[1] >= 0 else 'RET-1'))
            cl = census_class(dnc, msg, src, space) if not name.startswith('X') else name.split()[0]
            tally(r2, (cl, relation(o, model(P2, msg, src, space))))
            m = model(f, msg, src, space)
            if o != m:
                mm += 1
                if mm <= 12:
                    print('  MISMATCH %s src=%d space=%d native=%s model=%s' % (name[:40], src, space, dnc.show(o), dnc.show(m)))
        print('  native outcomes: %s' % fmt(kinds))
        print('  native vs p2 (the model\'s p2): %s' % fmt(r2))
        print('  model vs native: %d mismatches of %d' % (mm, len(cs)))
        bad += mm if not mutant else 0
        if mutant:
            continue
        if not ll:
            print('  T: no IR (clang failed)')
            bad += 1
            continue
        try:
            prog, _info, _ = T.translate(open(ll).read(), oneregion='base:end,src', ptreq=True, intphi=True, liveload=True,
                                         **mode)
        except T.Reject as e:
            print('  T intake: REFUSED (%s)' % str(e)[:160])
            bad += 1
            continue
        tk, dis = {}, 0
        for (name, msg, src, space), o in zip(cs, nat):
            t = dta.t_outcome(T, prog, msg, src, space)
            tally(tk, t[0] if t[0] != 'RET' else ('RET>=0' if t[1] >= 0 else 'RET-1'))
            if not dta.agree(o, t):
                dis += 1
                if dis <= 12:
                    print('  T DISAGREES %s native=%s T=%s' % (name[:40], dnc.show(o), t if t[0] != 'RET' else t[:2]))
        print('  T intake: ACCEPTED; T outcomes: %s; T disagrees with native on %d of %d' % (fmt(tk), dis, len(cs)))
        bad += dis
    print('DONE: rc %d' % (1 if bad else 0))
    return 1 if bad else 0


def main(argv):
    if len(argv) < 3 or argv[1] not in ('--predict', '--census', '--model-checks'):
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        return 2
    out = argv[2]
    if os.path.exists(out):
        print('OUTDIR %s exists' % out, file=sys.stderr)
        return 2
    os.makedirs(out)
    dnc = load(os.path.join(OBJ, 'dn_census.py'), 'dn_census', ['dn_census.py', out])
    if argv[1] == '--predict':
        return 1 if predict(dnc, out) else 0
    if argv[1] == '--model-checks':
        return model_checks(dnc)
    mutant = '--mutant' in argv and argv[argv.index('--mutant') + 1] == 'noroom'
    if '--mutant' in argv and not mutant:
        print('unknown mutant', file=sys.stderr)
        return 2
    only = argv[argv.index('--only') + 1].split(',') if '--only' in argv else None
    return census(dnc, out, mutant, only)


if __name__ == '__main__':
    sys.exit(main(sys.argv))
