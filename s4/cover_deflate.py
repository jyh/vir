#!/usr/bin/env python3
"""cover_deflate.py WORK STEP...: what do S4's streams ask of the compiled DEFLATE program? (PREDICTIONS-S4-DEFLATE-COVER.md)
WORK holds `run` and `cover` (run.c and cover.c, built for x86-64), `zinflate`, and what the steps write. No Lean and no proof is used here.
  listing       the jump table's first five columns are those of WORK/listing.tsv, which Emit.lean prints; functions 2 and 3 are the same code
  second        the second population (deflate_streams.py): the processor, zlib and the author agree on every stream. WORK/lean.tsv and
                WORK/lean.tsv.d, if they are there (CoverOracle.lean), must agree too, and then the committed table is checked or made
  jumps1        which way each conditional jump goes on the first population, and nothing written
  jumps         which way each conditional jump goes, on each population and with less room (S4-DEFLATE-JUMPS.tsv)
  demand        the room checks that never fail: the same runs, in cover_router.py's interpreter, ask for as much room earlier
  first, both   each of the program's own jumps is fixed, one way and then the other: which of these wrong programs does a population see?
  cells         each of the 137 constants that run.c puts in memory is made one too large: is it seen?
Every table is compared with the committed one. A missing one fails the step, unless S4_NEW_TABLES=1, which writes it. Exit 0 iff every step says ok."""
import collections, functools, hashlib, os, re, struct, subprocess, sys
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
import cover_router as cr
import deflate_streams

here = os.path.dirname(os.path.abspath(__file__))
BASE, STUBS, MAP = 0x200000000000, 0x100000, 0x2000000          # run.c's BASE; cover.c maps its page at BASE + MAP
FAULT, OVF, RES = 7, 11, 15                                     # the three error exits, by place in the listing
WIDE = min(6, os.cpu_count() or 2)
P = open(f'{here}/image/deflate.P.bin', 'rb').read()
H = f'{here}/image/deflate.H.bin'
JUMPS, SECOND, MUT, CELLS = (f'{here}/S4-{x}.tsv' for x in ('DEFLATE-JUMPS', 'RUN-2', 'DEFLATE-MUTANTS', 'DEFLATE-CELLS'))
CC = 'o no b ae e ne be a s ns p np l ge le g'.split()           # the conditions in the order of their codes
GOES = {FAULT: 'FAULT', OVF: 'OVF', RES: 'RES'}
tsv = lambda p: [l.rstrip('\n').split('\t') for l in open(p, encoding='utf-8')]


def keep(path, rows):
    """compare the table with the committed one; a missing one is an error, unless S4_NEW_TABLES is set: then it is written"""
    text = ''.join('\t'.join(map(str, r)) + '\n' for r in rows)
    if not os.path.exists(path):
        if not os.environ.get('S4_NEW_TABLES'):
            print('   MISSING:', os.path.basename(path), '(S4_NEW_TABLES=1 writes it)')
            return False
        open(path, 'w', encoding='utf-8').write(text)
        print('   written:', os.path.basename(path))
        return True
    same = open(path, encoding='utf-8').read() == text
    if not same:
        open(f'{work}/{os.path.basename(path)}', 'w', encoding='utf-8').write(text)
    print('  ', os.path.basename(path), 'is the committed one' if same else f'DIFFERS; the new one is in {work}')
    return same


# ---- the streams and the runs ----
@functools.cache
def first():
    """{(name, reading): job line}, X5's 313 streams, and their results in S4-RUN-1.tsv"""
    subprocess.run([sys.executable, f'{here}/start_image.py', 'jobs', f'{work}/jobs1.tsv'], check=True, stdout=subprocess.DEVNULL)
    return {(r[0], r[2]): '\t'.join(r) + '\n' for r in tsv(f'{work}/jobs1.tsv')}


@functools.cache
def second():
    d = f'{work}/s2'
    subprocess.run([sys.executable, f'{here}/deflate_streams.py', d], check=True, stdout=subprocess.DEVNULL)
    jobs = {(r[0], lit): f'{r[0]}\t{d}/{r[0]}.bin\t{lit}\t{r[2]}\n' for r in tsv(f'{d}/STREAMS.tsv') for lit in '01'}
    open(f'{work}/jobs2.tsv', 'w').writelines(jobs.values())       # what CoverOracle.lean reads
    return jobs


def size(job):
    return os.path.getsize(job.split('\t')[1])


def run(tag, jobs, exe='run', image=None, env={}, timeout='30'):
    """{key: (verdict, m, reason, env bytes, stack bytes, sha256 of the output or -)} for {key: job line}"""
    d = f'{work}/t/{tag}'
    os.makedirs(d, exist_ok=True)
    open(f'{d}/P.bin', 'wb').write(image or P)
    open(f'{d}/jobs', 'w').writelines(jobs.values())
    r = subprocess.run([f'{work}/{exe}', f'{d}/P.bin', H, 'x', d, f'{d}/jobs'], capture_output=True, text=True, env=os.environ | env | {'S4_TIMEOUT': timeout})
    out = {}
    for x in (l.split('\t') for l in r.stdout.splitlines()):
        if len(x) == 7:
            f = f'{d}/{x[0]}.{x[1]}.bin'
            out[x[0], x[1]] = (*x[2:], hashlib.sha256(open(f, 'rb').read()).hexdigest() if x[2] == 'DONE' and os.path.exists(f) else '-')
    for f in os.listdir(d):                                       # this run's own files
        os.unlink(f'{d}/{f}')
    os.rmdir(d)
    return out


def spread(tag, jobs, **k):
    """run, shared out over WIDE processes, the large streams first"""
    ks = sorted(jobs, key=lambda x: -size(jobs[x]))
    with ThreadPoolExecutor(WIDE) as e:
        parts = e.map(lambda i: run(f'{tag}{i}', {x: jobs[x] for x in ks[i::WIDE]}, **{a: v(i) if callable(v) else v for a, v in k.items()}), range(WIDE))
        return {a: b for p in parts for a, b in p.items()}


@functools.cache
def plain(which):
    return spread('plain', first() if which == 1 else second())


# ---- the jumps ----
def static(listing=''):
    """(place in the listing, byte offset, condition, goes to: a place, kind): the kind is the exit's name if it goes to an error exit; else
    `tag`, a test of a function's number; `copy`, the end of the loop that keeps a call's result; or `if`, an `if` of the source program"""
    listing = listing or listing_
    if not listing:
        return [(int(a), int(b), c, int(d), k) for a, b, c, d, k, *_ in tsv(JUMPS)[1:]]
    L = [r for r in tsv(listing) if r[0] == 'P']
    at = {int(r[1]): i for i, r in enumerate(L)}
    out = []
    for i, r in enumerate(L):
        if r[3].startswith('!jcc'):
            t = at[int(r[1]) + int(r[2]) + int(r[3].split()[2])]
            cc = r[3].split()[1]
            out.append((i, int(r[1]) - BASE, cc, t, GOES.get(t) or ('tag' if L[i - 1][3].startswith('cmp rdx, ') else 'copy' if cc == 'ae' else 'if')))
    return out


def stubbed(J):
    """the image with every conditional jump sent through a stub that marks which way it goes; a mark changes no register and no flag"""
    img = bytearray(P) + b'\xcc' * (STUBS - len(P))
    for k, (_, o, cc, *_) in enumerate(J):
        assert P[o] == 0x0f and P[o + 1] & 0xf0 == 0x80 and cc == CC[P[o + 1] & 15]
        nxt, s = o + 6, len(img)
        tgt = nxt + struct.unpack_from('<i', P, o + 2)[0]
        mark = lambda b, at: b'\xc6\x05' + struct.pack('<i', MAP + b - (at + 7)) + b'\x01'            # mov byte ptr [rip + ...], 1
        img += (P[o:o + 2] + struct.pack('<i', 12) + mark(2 * k, s + 6) + b'\xe9' + struct.pack('<i', nxt - (s + 18)) +
                mark(2 * k + 1, s + 18) + b'\xe9' + struct.pack('<i', tgt - (s + 30)))
        img[o:o + 6] = b'\xe9' + struct.pack('<i', s - (o + 5)) + b'\x90'
    return bytes(img)


def covered(J, tag, jobs, env={}):
    """({key: results}, {key: marks}) with the stubbed image"""
    n, img = 2 * len(J), stubbed(J)
    res = spread(tag, jobs, exe='cover', image=img, env=lambda i: {'COVER_OUT': f'{work}/{tag}{i}.cov', 'COVER_N': str(n)} | env)
    marks = {}
    for i in range(WIDE):
        if os.path.exists(f'{work}/{tag}{i}.cov'):
            marks |= {(r[0], r[1]): int(r[2], 2) for r in tsv(f'{work}/{tag}{i}.cov')}
            os.unlink(f'{work}/{tag}{i}.cov')
    return res, marks


@functools.cache
def marks_of(which):
    J = static()
    res, m = covered(J, f'c{which}', first() if which == 1 else second())
    ok = res == plain(which) and set(m) == set(res)
    print(f'   population {which}: {len(res)} runs of the stubbed image, results', 'those of the plain image' if ok else 'DIFFER')
    assert ok
    return m


def bits(m, n):
    """the marks of each jump: - no run came here, n never taken, t always taken, b both"""
    s = f'{m:0{2 * n}b}'
    return [{'00': '-', '10': 'n', '01': 't', '11': 'b'}[s[2 * k:2 * k + 2]] for k in range(n)]


def small_cover():
    """a few small streams that together mark all that the small streams of both populations mark"""
    jobs, marks = first() | second(), marks_of(1) | marks_of(2)
    ks, got, pick = [k for k in jobs if size(jobs[k]) < 1200], 0, []
    while (best := max(ks, key=lambda k: ((marks[k] & ~got).bit_count(), -size(jobs[k])))) and marks[best] & ~got:
        pick.append(best)
        got |= marks[best]
    return {k: jobs[k] for k in pick}


def step_jumps1():
    J = static()
    for k, v in sorted(collections.Counter(zip((s[4] for s in J), bits(functools.reduce(int.__or__, marks_of(1).values()), len(J)))).items()):
        print(f'   {v:5} {k[0]:6} {k[1]}')
    return True


def step_jumps():
    J = static()
    n = len(J)
    one = functools.reduce(int.__or__, marks_of(1).values())
    two = functools.reduce(int.__or__, marks_of(2).values(), one)
    room, pick, img, exits = 0, small_cover(), stubbed(J), set()
    rooms = [('COVER_ER', r) for r in range(0, 264, 8)] + [('COVER_SR', r) for r in range(16, 200, 8)]

    def go(vr):
        tag = f'{vr[0]}{vr[1]}'
        res = run(tag, pick, exe='cover', image=img, env={'COVER_OUT': f'{work}/{tag}.cov', 'COVER_N': str(2 * n), vr[0]: str(vr[1])})
        m = functools.reduce(int.__or__, (int(x[2], 2) for x in tsv(f'{work}/{tag}.cov')))
        os.unlink(f'{work}/{tag}.cov')
        return {x[0] for x in res.values()}, m
    with ThreadPoolExecutor(WIDE) as e:
        for vs, m in e.map(go, rooms):
            exits |= vs
            room |= m
    rows, count = [('place', 'offset', 'condition', 'goes_to', 'kind', 'first', 'both_populations', 'with_less_room')], collections.Counter()
    for s, *w in zip(J, *(bits(x, n) for x in (one, two, room | two))):
        rows.append((*s, *w))
        count[s[4], *w] += 1
    print(f'   {n} jumps; {len(pick)} small streams at {len(rooms)} rooms, exits {sorted(exits)}')
    for k, v in sorted(count.items()):
        print(f'   {v:5} {k[0]:8} first {k[1]}, both {k[2]}, with less room {k[3]}')
    print('   `if`s still one way:', *(f'{r[0]}/{r[6]}' for r in rows[1:] if r[4] == 'if' and r[6] != 'b'))
    return keep(JUMPS, rows)


# ---- the room checks, in the interpreter ----
class Region(dict):
    """the interpreter's memory: it may write any cell of the region, and a cell not written yet reads 0"""
    def __init__(self, L0):
        self.L0 = L0

    def __contains__(self, a):
        return dict.__contains__(self, a) or 0 <= a - cr.REGION < 8 * self.L0

    def __missing__(self, a):
        assert 0 <= a - cr.REGION < 8 * self.L0, hex(a)
        return 0


def demand_of(a):
    """run one stream in cover_router.py's interpreter: {place: how often the check asked for more than any check of its kind before it}, {place: visits}"""
    job, listing = a                                              # a process of its own: it gets the path, not this module's `work`
    name, path, lit, om = job.rstrip('\n').split('\t')
    om, data = int(om), open(path, 'rb').read()
    n = len(data)
    X, L0 = 2080 + n + om + 1393, n + om + 3473 + 153
    m = cr.Machine([r[:4] for r in tsv(listing) if r[0] == 'P'])
    S = cr.State([], cr.ROOM - 16, cr.ROOM - 8)
    M = S.M = Region(L0)                                          # run.c's start state: a cell of the region that it does not set is 0
    tables = [int(x) for t in ('LBASE', 'LEXTRA', 'DBASE', 'DEXTRA', 'ORDER') for x in re.search(
        r'static const int ' + t + r'\[\d+\] = \{([^}]*)\}', open(f'{here}/run.c', encoding='utf-8').read()).group(1).split(',')]
    for i, v in [(15, n), (16, om), (17, int(lit)), (2079, X), *((2080 + i, b) for i, b in enumerate(data)), *((X + 16 + i, v) for i, v in enumerate(tables))]:
        M[cr.REGION + 8 * i] = v
    M |= {cr.CB: 0, cr.CB + 8: 0, cr.CB + 16: cr.ENVLO, cr.CB + 24: cr.STKLO, cr.ENV0: cr.REGION, cr.ENV0 + 8: L0}
    top, high, visits, inside = {'e': cr.ROOM - 16, 's': cr.ROOM - 8}, {'e': 0, 's': 0}, collections.Counter(), collections.Counter()
    more = collections.Counter()
    place = {a: i for i, (a, _, _) in enumerate(m.order)}
    for i, (a, _, t) in enumerate(m.order):
        if t.startswith('!jcc b '):
            back = [x[2] for x in m.order[i - 6:i]]
            kind = 'e' if any('[rbx + 16]' in x for x in back) else 's' if any('[rbx + 24]' in x for x in back) else None
            assert kind, (i, back)
            p, _, text = m.order[i - 1]
            r0, r1 = (m.operand(x)[0] for x in text.partition(' ')[2].split(', '))

            def step(S, f=m.I[p], r0=r0, r1=r1, i=i, k=kind):
                want = top[k] - r0(S) + r1(S)
                visits[i] += 1
                if want > high[k]:
                    high[k] = want
                    more[i] += 1
                return f(S)
            m.I[p] = step
    I = m.I
    for _ in range(60000):                                        # the loop at H: call the step, then pass its two result words on
        S.R['rsp'] = cr.RSP0 + 8
        S.push(0)
        pc = cr.BASE
        while pc:
            pc = I[pc](S)
        assert M[cr.CB] == 0
        S.R['r12'] = cr.ENV0
        M[cr.ENV0], M[cr.ENV0 + 8] = M[S.R['r14']], M[S.R['r14'] + 8]
        if M[cr.REGION] in (98, 99):
            return name, lit, 'DONE' if M[cr.REGION] == 98 else 'REJECT', cr.sg(M[cr.REGION + 24]), dict(more), dict(visits), dict(high)
    return name, lit, 'no end', 0, {}, {}, {}


def step_demand():
    jobs = small_cover()
    R = plain(1) | plain(2)
    J = {s[0]: r for s, r in zip(static(), tsv(JUMPS)[1:]) if s[4] == 'RES'}
    more, visits, ok = collections.Counter(), collections.Counter(), True
    with ProcessPoolExecutor(WIDE) as e:
        for name, lit, v, m, a, b, high in e.map(demand_of, [(j, f'{work}/listing.tsv') for j in sorted(jobs.values(), key=lambda j: -size(j))]):
            ok = ok and (v, str(m)) == R[name, lit][:2]
            more.update(a), visits.update(b)
    turn = {i for i, r in J.items() if r[7] == 'b'}
    print(f'   {len(jobs)} streams in the interpreter, verdict and length', 'as on the processor' if ok else 'DIFFER',
          f'; {sum(visits.values())} visits to {len(visits)} of the {len(J)} room checks')
    print(f'   checks that ask for more room than all before them, in some run: {len(more)};', 'the same' if set(more) == turn else f'NOT the same {sorted(set(more) ^ turn)}',
          f'as the {len(turn)} that fail in some run with less room; never visited: {sorted(set(J) - set(visits))}')
    return ok and set(more) == turn


# ---- wrong programs ----
def fixed_jump(o, way):
    """the image with the jump at offset o never taken (n) or always taken (t)"""
    img = bytearray(P)
    img[o:o + 6] = b'\x90' * 6 if way == 'n' else b'\xe9' + struct.pack('<i', struct.unpack_from('<i', P, o + 2)[0] + 1) + b'\x90'
    return bytes(img)


def look(tag, jobs, ref, chunks, **k):
    """are the results those of the right program? stops at the first chunk with a difference"""
    ks = list(jobs)
    for a, b in zip((0, *chunks), (*chunks, None)):
        part = {x: jobs[x] for x in ks[a:b]}
        got = run(tag, part, **k)
        if any(got.get(x, ('', ''))[:3] + got.get(x, ('', ''))[5:] != ref[x][:3] + ref[x][5:] for x in part):
            return 'seen'
        if b is None or b >= len(ks):
            return 'not seen'


def fixed_jumps(which):
    J, jobs, ref, marks = static(), first() if which == 1 else second(), plain(which), marks_of(which)
    n, order = len(J), sorted(jobs, key=lambda k: size(jobs[k]))
    prog = [(k, s) for k, s in enumerate(J) if s[4] not in GOES.values()]

    def go(x):
        (k, s), way = x
        bit = 1 << (2 * n - 1 - (2 * k + (way == 'n')))           # the direction that the wrong program has lost
        todo = {a: jobs[a] for a in order if marks[a] & bit}
        return (s[0], way), look(f'm{which}-{s[0]}{way}', todo, ref, (2, 8, 40, 150), image=fixed_jump(s[1], way), timeout='2') if todo else 'no stream goes there'
    with ThreadPoolExecutor(WIDE) as e:
        return dict(e.map(go, [(p, w) for p in prog for w in 'nt']))


def step_first():
    r = fixed_jumps(1)
    print('   the first population:', dict(collections.Counter(r.values())))
    print('   gone through, not seen:', *(f'{i}{w}' for (i, w), v in r.items() if v == 'not seen'))
    return keep(MUT.replace('MUTANTS', 'MUTANTS-1'), [('place', 'fixed', 'first'), *((i, w, v) for (i, w), v in r.items())])


def step_both():
    a, b = {(int(x[0]), x[1]): x[2] for x in tsv(MUT.replace('MUTANTS', 'MUTANTS-1'))[1:]}, fixed_jumps(2)
    join = lambda x, y: 'seen' if 'seen' in (x, y) else 'not seen' if 'not seen' in (x, y) else x
    c = {k: join(a[k], b[k]) for k in a}
    print('   the second population alone:', dict(collections.Counter(b.values())))
    print('   both together:', dict(collections.Counter(c.values())))
    print('   gone through, not seen:', *(f'{i}{w}' for (i, w), v in c.items() if v == 'not seen'))
    return keep(MUT, [('place', 'fixed', 'first', 'second', 'both'), *((*k, a[k], b[k], c[k]) for k in a)])


def step_cells():
    """cell X + k, k = 16 to 152, one too large"""
    names = [(t, i) for t, n in (('LBASE', 29), ('LEXTRA', 29), ('DBASE', 30), ('DEXTRA', 30), ('ORDER', 19)) for i in range(n)]
    one = {k: j for k, j in first().items() if k[1] == '0' and plain(1)[k][0] != '-'}
    big = [k for k in one if k[0].startswith('ii-') and '-l0-' not in k[0]]
    one = {k: one[k] for k in big[::7] + [k for k in one if k not in big[::7]]}
    two = {k: j for k, j in second().items() if k[1] == '0'}
    aim = {('LBASE', i): f'l-{257 + i}' for i in range(29)} | {('LEXTRA', i): f'l-{257 + i}' for i in range(29)}
    aim |= {('DBASE', i): f'v-{i}' for i in range(30)} | {('DEXTRA', i): f'v-{i}' for i in range(30)}
    nothing = {'COVER_OUT': '/dev/null', 'COVER_N': '0'}

    def go(k):
        env = nothing | {'COVER_CELL': str(16 + k)}
        a = look(f'k1-{k}', one, plain(1), (2, 8, 40), exe='cover', env=env, timeout='2')
        key = (aim.get(names[k], 'r-18-most'), '0')
        b = look(f'k2-{k}', {key: two[key]} | two, plain(2), (1, 40), exe='cover', env=env, timeout='2')
        return (*names[k], a, b)
    assert look('k0', {k: two[k] for k in list(two)[:20]}, plain(2), (), exe='cover', env=nothing, timeout='2') == 'not seen'
    with ThreadPoolExecutor(WIDE) as e:
        rows = list(e.map(go, range(137)))
    for p, c in (('first', 2), ('second', 3)):
        print(f'   {p} population: {sum(r[c] == "seen" for r in rows)} of 137 wrong constants seen; not seen:', *(f'{r[0]}[{r[1]}]' for r in rows if r[c] != 'seen'))
    return keep(CELLS, [('table', 'entry', 'first', 'second'), *rows])


# ---- the second population ----
def step_second():
    R = plain(2)
    S = {r[0]: r for r in tsv(f'{work}/s2/STREAMS.tsv')}

    def zlib(n):
        r = subprocess.run([f'{work}/zinflate', f'{work}/s2/{n}.bin', f'{work}/s2/{n}.z'], capture_output=True, text=True, check=True).stdout.split()
        b = open(f'{work}/s2/{n}.z', 'rb').read()
        return n, (('DONE', str(len(b)), hashlib.sha256(b).hexdigest()) if r[0] == 'ACCEPT' and len(b) <= int(S[n][2]) else ('REJECT',))
    with ThreadPoolExecutor(WIDE) as e:
        Z = dict(e.map(zlib, S))
    z = [n for n in S if not (R[n, '0'][0] == Z[n][0] and (Z[n][0] == 'REJECT' or (R[n, '0'][1], R[n, '0'][5]) == Z[n][1:]))]
    said = lambda r: 'A' if r[0] == 'DONE' else 'R' + r[2] if r[0] == 'REJECT' else r[0]
    author = [(n, lit, S[n][5 + int(lit)], said(R[n, lit])) for n, lit in R if S[n][5 + int(lit)] != said(R[n, lit])]
    print(f'   {len(S)} streams, {len(R)} runs; repaired reading: {len(S) - len(z)} of {len(S)} as zlib (with the output limit)', *z[:5])
    print(f'   verdict and reason as the author wrote them: {len(R) - len(author)} of {len(R)}', *author[:6])
    ok, rows = not z and not author, [('name', 'class', 'lit', 'OUTMAX', 'native', 'm', 'reason', 'env_bytes', 'stack_bytes', 'output_sha256')]
    rows += [(n, S[n][1], lit, S[n][2], *R[n, lit]) for n, lit in R]
    if os.path.exists(f'{work}/lean.tsv'):
        L, bad, words = {(r[0], r[1]): r[2:] for r in tsv(f'{work}/lean.tsv')}, [], collections.defaultdict(set)
        for k, r in R.items():
            v = L.get(k, ['none'])
            if v[0] == 'ok':
                good = r[:2] == ('DONE', v[1]) and hashlib.sha256(open(f'{work}/lean.tsv.d/{k[0]}.{k[1]}.bin', 'rb').read()).hexdigest() == r[5]
            else:
                good = r[0] == 'REJECT' and v[0] == 'error'
                words[r[2]].add(v[1] if len(v) > 1 else '')
            bad += [] if good else [k]
        print(f'   the Lean source (VIRDeflate.run): {len(R) - len(bad)} of {len(R)}', *bad[:5])
        print('   reason codes and the source\'s words:', dict(sorted(((int(k), sorted(v)) for k, v in words.items()))))
        ok = ok and not bad and len(L) == len(R) and all(len(v) == 1 for v in words.values())
    return keep(SECOND, [rows[0], *sorted(rows[1:])]) and ok


def step_listing():
    a, b = static(f'{work}/listing.tsv'), static()
    print(f'   {len(a)} conditional jumps in the listing,', 'those of the jump table' if a == b else 'NOT those of the jump table')
    L = [r for r in tsv(f'{work}/listing.tsv') if r[0] == 'P']
    at = {int(r[1]): i for i, r in enumerate(L)}
    to = lambda i: at.get(int(L[i][1]) + int(L[i][2]) + int(L[i][3].split()[-1]))
    tags = [s[0] for s in a if s[4] == 'tag']                     # in fours: where does each place go for function 0, 1, 2 and 3?
    sites = {tuple(to(next(i for i in range(x, len(L)) if L[i][3].startswith('!jmp'))) for x in tags[k:k + 4]) for k in range(0, len(tags), 4)}
    (f,) = sites
    ends = (*f[1:], len(L))
    # a jump inside a function is compared by its distance from the function's first instruction, any other jump by the place it goes to
    goal = lambda i, x, y: ('function', f.index(to(i))) if to(i) in f else ('inside', to(i) - x) if x <= to(i) < y else ('place', to(i))
    code = [[L[i][3] if L[i][3][0] != '!' else (*L[i][3].split()[:-1], *goal(i, x, y)) for i in range(x, y)] for x, y in zip(f, ends)]
    print(f'   the {len(tags) // 4} places that call a function value go to the same four functions, at {f}; functions 2 and 3 are',
          'the same code' if code[2] == code[3] else 'NOT the same code', f'({len(code[3])} instructions)')
    return a == b and code[2] == code[3] and code[1] != code[2]


work, listing_ = '', ''


def main():
    global work, listing_
    work = os.path.abspath(sys.argv[1])
    os.makedirs(f'{work}/t', exist_ok=True)
    if not os.path.exists(JUMPS):
        listing_ = f'{work}/listing.tsv'
    ok = True
    for s in sys.argv[2:]:
        print('COVER-STEP', s)
        r = globals()['step_' + s]()
        print('COVER-END', s, 'ok' if r else 'NOT OK', flush=True)
        ok = ok and r
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
