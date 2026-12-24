#!/usr/bin/env python3
"""cjson_cellfree.py: row 1055 (READ-1055 F1): do cJSON_Minify's two indices stay small when the CELLS ARE FORGOTTEN? No Lean is run.

usage: python3 -I -B tools/cjson_cellfree.py [--selftest]     (any cwd)

Stage 3 asks that every number that a reachable state computes fits its machine word. This tool walks EVERY state (block, into, json) that the program can reach when each byte that it loads may be anything, so each test may go either way,
and a load, a store, or a pointer step outside of the buffer ends the run there. The program is the LLVM text that T reads (object-NEXT887/obj/cjson_minify_v1710.O0.ll); the walk is written here and shares nothing with T.
A pointer step is checked as T's `--movechk` does it: the byte before the new place must be in the buffer. The report has the walk without that check too (the plain term).
For each buffer length L from 1 to 12 it prints the largest json and into, and whether into <= json at every block's entry.
--selftest: P1 with into moved twice at one store, into <= json fails; P2 with the bound of a load taken out, the walk passes its limit on json (it would go on for ever).
LIMITS: lengths 1 to 12 only, and a walk is no proof; the tests' own operands are bytes and are not looked at.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LL = os.path.join(ROOT, 'object-NEXT887', 'obj', 'cjson_minify_v1710.O0.ll')
SLOT = {'%json.addr': 'j', '%into': 'w'}


def blocks():
    t = open(LL, encoding='utf-8').read()
    f = re.search(r'^define[^\n]*@cJSON_Minify[^\n]*\{\n(.*?)^\}', t, re.M | re.S).group(1)
    out, cur = {}, 'entry'
    for ln in f.split('\n'):
        m = re.match(r'^([\w.$-]+):', ln)
        if m:
            cur = m.group(1)
        elif ln.strip() and not ln.strip().startswith('#dbg'):
            out.setdefault(cur, []).append(re.sub(r', !dbg.*', '', ln.strip()))
    return out


def run(ins, w, j, L, probe, unbounded):
    """one block from (w, j): the state after it and its successors; None if the run ends in it"""
    st, reg = {'w': w, 'j': j}, {'%json': 0}
    for x in ins:
        m = re.match(r'(%[\w.]+) = load ptr, ptr (%[\w.]+)', x)
        if m:
            reg[m.group(1)] = st[SLOT[m.group(2)]]
            continue
        m = re.match(r'(%[\w.]+) = getelementptr inbounds (?:nuw )?i8, ptr (%[\w.]+), i(?:32|64) (\d+)', x)
        if m:
            o = reg[m.group(2)] + int(m.group(3))
            if probe and not (o == 0 or 0 <= o - 1 < L):
                return None
            reg[m.group(1)] = o
            continue
        m = re.match(r'store ptr (%[\w.]+), ptr (%[\w.]+)', x)
        if m:
            st[SLOT[m.group(2)]] = reg[m.group(1)]
            continue
        m = re.match(r'%[\w.]+ = load i8, ptr (%[\w.]+)', x) or re.match(r'store i8 [^,]+, ptr (%[\w.]+)', x)
        if m:
            if not 0 <= reg[m.group(1)] < L and not (unbounded and x.startswith('%')):
                return None
            continue
        if x.startswith('br '):
            return st['w'], st['j'], re.findall(r'label %([\w.$-]+)', x)
        if x.startswith('ret '):
            return st['w'], st['j'], []
        if not re.match(r'%[\w.]+ = (alloca|icmp|sext|zext|phi|xor|or|and)\b', x):
            raise SystemExit('REFUSED: an instruction that this walk does not know: %s' % x)
    raise SystemExit('REFUSED: a block with no end')


def walk(bs, L, probe, unbounded=False, cap=64):
    seen, todo, bad = {('entry', 0, 0)}, [('entry', 0, 0)], []
    while todo:
        b, w, j = todo.pop()
        if j > cap:
            return None, seen
        r = run(bs[b], w, j, L, probe, unbounded)
        if r is None:
            continue
        for s in r[2]:
            c = (s, r[0], r[1])
            if c not in seen:
                seen.add(c)
                todo.append(c)
                if r[0] > r[1]:
                    bad.append(c)
    return bad, seen


def selftest():
    bs = blocks()
    m = {b: list(v) for b, v in bs.items()}
    k = next(i for i, x in enumerate(m['if.else96' if 'if.else96' in m else 'if.else92']) if re.match(r'%[\w.]+ = getelementptr', x) and i > 3)
    b = 'if.else96' if 'if.else96' in m else 'if.else92'
    m[b][k] = m[b][k].replace('i32 1', 'i32 2')
    p1 = bool(walk(m, 5, True)[0]) and walk(bs, 5, True)[0] == []
    p2 = walk(bs, 5, False, unbounded=True)[0] is None
    print('selftest: P1 %s P2 %s' % (p1, p2))
    return 0 if p1 and p2 else 1


def main(argv):
    if argv[1:] == ['--selftest']:
        return selftest()
    if argv[1:]:
        print('REFUSED: no argument but --selftest')
        return 5
    bs = blocks()
    ok = True
    for probe in (True, False):
        print('%s: %d blocks' % ('with the pointer check' if probe else 'without it', len(bs)))
        for L in range(1, 13):
            bad, seen = walk(bs, L, probe)
            J, W = max(j for _, _, j in seen), max(w for _, w, _ in seen)
            good = bad == [] and J <= L + 1 and W <= L
            ok = ok and good
            print('  L %2d: %5d states, json at most L%+d, into at most L%+d, into <= json: %s' % (L, len(seen), J - L, W - L, bad == []))
    print('ALL WITHIN json <= L + 1, into <= L, into <= json' if ok else 'NOT SO')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
