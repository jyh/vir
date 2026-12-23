#!/usr/bin/env python3
"""cares_whole_s2a.py — STATUS-vir row 792 S2a (PRICE-CARES-WHOLE-0B): are the whole function's blocks b15..b44 the 1.12.0
writer's b0..b29 up to a SLOT MAP, arm by arm? No Lean. Both terms are cut_planner.EXTRA's hardened ones (`cares_encode_fixed_mcvj`,
`cares_whole_j`), each refused unless T regenerates its committed TL file.

usage: python3 -I tools/cares_whole_s2a.py [--show N]   (any cwd; --show prints the first N differing arms in full)
       python3 -I tools/cares_whole_s2a.py --selftest   (the arms that must go red)

THE MAP (derived from T's own info, never typed):
- a writer slot maps to the whole's slot of the SAME NAME (T names a slot by its C variable or its .addr);
- the writer's buffer cap (its capvar cap that is not `name`) maps to the whole's heap cap (info['heapcap']): both are the base of
  the buffer the loop writes through `q`;
- numerically named slots (T's i1 temporaries, named by instruction number) map in order;
- anything else is unmapped and printed. Every whole slot not in the map's image is FRAME: a mapped block must pass it through
  unchanged (`x.i` at its own position in every jump), or the arm DIFFERS.
NORMALISATION per arm, both sides: every `x.i` becomes its slot's (mapped) name; a jump's tag k becomes k + 15 on the writer's
side; bound names (T's cv…, cmp…, pj_…, mc…) are renumbered by first appearance; a jump's tuple becomes {slot: value} with the
whole's identity frame entries removed. Two arms are EQUAL iff their normalised step lists and leaves are equal.
"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OFFSET = 15


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


CP = load('cut_planner')


def term(key):
    name, ll, flags, tl = [p for p in CP.EXTRA if p[0] == key][0]
    prog, info, same, *_ = CP.build(name, ll, flags, tl)
    if not same:
        raise CP.Refuse('%s: T does not regenerate %s' % (key, tl))
    return prog, info


def slot_map(wi, hi):
    wl, hl = [n for _, n in wi['layout']], [n for _, n in hi['layout']]
    m, unmapped = {}, []
    wcaps = [c[4:] for c in wi['capvar']]
    wbuf = [c for c in wcaps if c != 'name']
    hheap = [h for h, _ in hi.get('heapcap', [])]
    wnum = [n for n in wl if n.isdigit()]
    hnum = [n for n in hl if n.isdigit()]
    for n in wl:
        if n in hl and not n.isdigit():
            m[n] = n
        elif n in wbuf and len(wbuf) == 1 and len(hheap) == 1:
            m[n] = hheap[0]
        elif n.isdigit() and len(wnum) == len(hnum):
            m[n] = hnum[wnum.index(n)]
        else:
            unmapped.append(n)
    return m, unmapped, wl, hl


def canon(body):
    """The block with every binder (a letOp's c[3], a letE's c[2]) and its ('var', name) uses renamed B0, B1, … in first-appearance
    order, so T's instruction-numbered names (`2_raw` against `33_raw`) compare; constants and the state `x` are untouched."""
    names = {}

    def collect(o):
        if isinstance(o, tuple) and o:
            if o[0] == 'letOp' and isinstance(o[3], str):
                names.setdefault(o[3], 'B%d' % len(names))
            elif o[0] == 'letE' and isinstance(o[2], str):
                names.setdefault(o[2], 'B%d' % len(names))
        if isinstance(o, (tuple, list)):
            for e in o:
                collect(e)
    collect(body)

    def ren(o):
        if isinstance(o, list):
            return [ren(e) for e in o]
        if not isinstance(o, tuple) or not o:
            return o
        if len(o) == 2 and o[0] == 'var' and o[1] in names:
            return ('var', names[o[1]])
        if o[0] == 'letOp':
            return ('letOp', ren(o[1]), ren(o[2]), names.get(o[3], o[3]), ren(o[4]))
        if o[0] == 'letE':
            return ('letE', ren(o[1]), names.get(o[2], o[2]), ren(o[3]))
        return tuple(ren(e) for e in o)
    return ren(body)


def arms(c, prefix=()):
    """cut_planner.arms, but a JOINED letE (row 558's form: a non-ret bound code) is ONE step whose text prints the whole bound
    code (CP.short), since the hardened terms are full of them and cut_planner's pinned walk refuses them."""
    if c[0] == 'letE' and c[1][0] != 'ret':
        yield from arms(c[3], prefix + (('letJ', 'letJ %s := %s' % (c[2], CP.short(c[1])), False, ''),))
        return
    st = CP.node_step(c)
    if st is None:
        yield prefix, ('ret ' + CP.short(c[1])) if c[0] == 'ret' else ('JUMP ' + CP.short(c[2]))
    elif c[0] == 'ite':
        yield from arms(c[2], prefix + (st + ('then',),))
        yield from arms(c[3], prefix + (st + ('else',),))
    else:
        yield from arms(CP.child(c), prefix + (st + ('',),))


BOUND = re.compile(r'\b(?:cv|cmp|pj_|mc|pz|cl|ld|st|tmp)[A-Za-z0-9_.]*')


def norm_arm(steps, leaf, names, tagoff, frame=None):
    """(normalised step texts, normalised leaf) for one arm; names[i-1] is slot x.i's (mapped) name."""
    seen = {}

    def bound(m):
        return seen.setdefault(m.group(0), 'B%d' % len(seen))

    def slots(t):
        return re.sub(r'\bx\.(\d+)\b', lambda m: '<%s>' % (names[int(m.group(1)) - 1] if m.group(1) != '0' else 'TAG'), t)
    out = [BOUND.sub(bound, slots(s[1])) + ('/' + s[3] if s[3] else '') for s in steps]
    if leaf.startswith('JUMP '):
        inner = leaf[len('JUMP '):].strip()
        if not (inner.startswith('(') and inner.endswith(')')):
            raise CP.Refuse('a jump leaf this reader does not split: %s' % leaf[:80])
        parts = split_top(inner[1:-1])
        tag = int(re.fullmatch(r'\((\d+),\)', parts[0]).group(1)) + tagoff
        vals = {}
        for i, v in enumerate(parts[1:], start=1):
            if i > len(names):   # the tuple's terminator
                continue
            nv = BOUND.sub(bound, slots(v))
            if frame is not None and names[i - 1] in frame and nv == '<%s>' % names[i - 1]:
                continue   # an identity frame entry
            vals[names[i - 1]] = nv
        lf = ('JUMP', tag, tuple(sorted(vals.items())))
    else:
        lf = ('LEAF', BOUND.sub(bound, slots(leaf)))
    return out, lf


def split_top(s):
    parts, depth, cur = [], 0, ''
    for c in s:
        if c in '([{':
            depth += 1
        elif c in ')]}':
            depth -= 1
        if c == ',' and depth == 0:
            parts.append(cur.strip())
            cur = ''
        else:
            cur += c
    if cur.strip():
        parts.append(cur.strip())
    return parts


def compare(wp, wi, hp, hi, pairs, show=0):
    m, unmapped, wl, hl = slot_map(wi, hi)
    frame = set(hl) - set(m.values())
    wnames = [m.get(n, '?' + n) for n in wl]
    wb, hb = CP.blocks_of(wp, wi), CP.blocks_of(hp, hi)
    rows, shown = [], 0
    for w, h in pairs:
        wa = [norm_arm(st, lf, wnames, OFFSET) for st, lf in arms(canon(wb[w][2]))]
        ha = [norm_arm(st, lf, hl, 0, frame) for st, lf in arms(canon(hb[h][2]))]
        eq = wa == ha
        first = None
        if not eq:
            for k, (a, b) in enumerate(zip(wa, ha)):
                if a != b:
                    first = (k, a, b)
                    break
            if first is None:
                first = ('arm count', len(wa), len(ha))
            if shown < show:
                print('  DIFF b%d %s vs b%d %s: %s' % (w, wi['labels'][w], h, hi['labels'][h], repr(first)[:900]))
                shown += 1
        rows.append((w, h, wi['labels'][w], hi['labels'][h], len(wa), len(ha), eq))
    return rows, m, unmapped, frame


def main(argv):
    if '--selftest' in argv:
        return selftest()
    show = int(argv[argv.index('--show') + 1]) if '--show' in argv else 0
    wp, wi = term('cares_encode_fixed_mcvj')
    hp, hi = term('cares_whole_j')
    pairs = [(w, w + OFFSET) for w in range(0, 30)]
    rows, m, unmapped, frame = compare(wp, wi, hp, hi, pairs, show)
    print('MAP (derived): %s; unmapped writer slots: %s; FRAME (whole slots the loop must pass through): %s'
          % (', '.join('%s->%s' % kv for kv in m.items()), unmapped or 'none', sorted(frame)))
    for w, h, lw, lh, na, nb, eq in rows:
        print('  writer b%-2d %-20s whole b%-2d %-20s arms %d/%d  %s' % (w, lw, h, lh, na, nb, 'EQUAL' if eq else 'DIFF'))
    ne = sum(1 for r in rows if r[6])
    print('S2a: %d of %d mapped blocks EQUAL up to the slot map; DIFF: %s' % (
        ne, len(rows), ', '.join('b%d/b%d' % (r[0], r[1]) for r in rows if not r[6]) or 'none'))
    print('LIMITS: arm text as cut_planner prints it (short), not the Lean term; a bound-name class outside BOUND would read as a '
          'difference, never as an equality; the map is by name, so two slots that swap meaning under one name are not seen.')
    return 0


def selftest():
    fails = []
    wp, wi = term('cares_encode_fixed_mcvj')
    hp, hi = term('cares_whole_j')
    # T1 a block compared with ITSELF (the whole's b22 against b22, no offset, identity map) is EQUAL: the normaliser is stable
    hb = CP.blocks_of(hp, hi)
    a = [norm_arm(st, lf, [n for _, n in hi['layout']], 0) for st, lf in arms(hb[22][2])]
    if a != [norm_arm(st, lf, [n for _, n in hi['layout']], 0) for st, lf in arms(hb[22][2])]:
        fails.append('T1 a block is not equal to itself')
    # T2 a shifted pair (writer b7 against whole b23, one block off) DIFFERS: the comparison can fail
    rows = compare(wp, wi, hp, hi, [(7, 23)])[0]
    if rows[0][6]:
        fails.append('T2 writer b7 read EQUAL to whole b23 (one block off)')
    # T3 the map sends the writer's buffer cap to the whole's heap cap, and name to name
    m = slot_map(wi, hi)[0]
    if m.get('name') != 'name' or m.get('q0') != (hi['heapcap'][0][0] if hi.get('heapcap') else None):
        fails.append('T3 the map does not send name->name and the buffer cap to the heap cap: %r' % m)
    # T4 the binder renaming does work: writer b4 / whole b19 is EQUAL with canon, and DIFFERS with canon switched off
    global canon
    keep = canon
    with_canon = compare(wp, wi, hp, hi, [(4, 19)])[0][0][6]
    canon = lambda b: b
    try:
        without = compare(wp, wi, hp, hi, [(4, 19)])[0][0][6]
    finally:
        canon = keep
    if not (with_canon and not without):
        fails.append('T4 b4/b19 is not EQUAL with canon and DIFF without it (%s, %s)' % (with_canon, without))
    print('SELFTEST %s: %d arm(s) failed%s' % ('PASS' if not fails else 'FAIL', len(fails), ''.join('\n  ' + f for f in fails)))
    return 0 if not fails else 1


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except CP.Refuse as e:
        print('REFUSED: %s' % e)
        sys.exit(5)
