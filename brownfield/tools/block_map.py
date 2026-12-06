#!/usr/bin/env python3
"""block_map.py — T's term, block by block, read from T's own AST (STATUS-vir row 586 stage 3; RESULTS-SUDO-D6-SRC).

usage: python3 -I tools/block_map.py FILE.ll [--layer] [--no-default] [--movechk] [--movechk-join] [--cap-var] [--frame-cap] [--all-ops]
       [--poison-join] [--movechk-formed] [--heap-cap] [--out-tag] [--gep-chain] [--in-tag K] [--ret-heap]   (T's names)
       (any cwd; T is tools/llvm2s1.py beside this file)

Prints the entry's jump, then for every dispatcher block: its memory ops (load / store with their operands), its `ite` conditions
(a `.prim` such as `not[…]` or `eq[add[x.6, (1,)], (0,)]`, or a bound variable, which is a constant after substitution), and every
JUMP with its full state tuple. State slots print as `x.<i>` (x.0 the tag). `--all-ops` also prints the pure `.m` ops. A summary
line counts loads, stores, `.m` ops and `.prim .not` conditions IN THE DISPATCHER. The entry's own ops (the `ofInt`s of the scalar
arguments) are not walked, so `m` is the census's count minus the entry's (D6: 31 here, 33 in PREDICTIONS-SUDO-D6-CV0).
Why: row 586's stage 3 was green at its first build because this map was read BEFORE any Lean. It found the negated data tests that
need SrcRN's split, and the state invariant (t <= o) that bounded the walk. Row 585's stage 3, written without it, took 6 runs.
Read a jump target's state here; never guess it.
⚠️ A KNOWN SPLIT (row 610, RESULTS-CUT-PLANNER): the loop below takes ANY eq-headed `ite` as a tag test. Under --no-default the last
block IS the chain's final else, so when it begins with an eq guard it prints as TWO blocks: m2's while.end (tag 9, its movechk
guard t + 1 = 0) prints as "block 9" (the guard's then arm) and "default (block 10)" (its else arm), the guard itself nowhere.
Count tags from T's labels, not from this map's headers; tools/cut_planner.py reads tag tests exactly and checks this map against T.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def short(o):
    t = o[0]
    if t == 'var':
        return str(o[1])
    if t in ('fst', 'snd'):
        path, x = [], o
        while x[0] in ('fst', 'snd'):
            path.append(x[0])
            x = x[1]
        if x[0] == 'var' and path and path[0] == 'fst' and all(p == 'snd' for p in path[1:]):
            return '%s.%d' % (x[1], len(path) - 1)
        if x[0] == 'var' and path and all(p == 'snd' for p in path):
            return '%s.%d+' % (x[1], len(path))
        return '%s(%s)' % ('.'.join(path), short(x))
    if t == 'prim':
        return '%s[%s]' % (o[1], ', '.join(short(a) for a in o[2]))
    if t == 'pair':
        items, x = [], o
        while x[0] == 'pair':
            items.append(short(x[1]))
            x = x[2]
        items.append(short(x))
        return '(' + ', '.join(items) + ')'
    if t == 'code':
        return '<code>'
    return repr(o[1:])[:30]


def walk(c, ind, cnt, all_ops):
    t, pad = c[0], '  ' * ind
    if t == 'ret':
        print(pad + 'ret ' + short(c[1]))
    elif t == 'letE':
        print(pad + 'letE %s := %s' % (c[2], short(c[1][1]) if c[1][0] == 'ret' else c[1][0]))
        walk(c[3], ind, cnt, all_ops)
    elif t == 'letOp':
        op = c[1]
        if isinstance(op, str):
            cnt[op] = cnt.get(op, 0) + 1
            print(pad + 'letOp %s %s [%s]' % (c[3], op, ', '.join(short(a) for a in c[2])))
        else:
            cnt['m'] = cnt.get('m', 0) + 1
            if all_ops:
                print(pad + 'letOp %s m:%s [%s]' % (c[3], repr(op[1:])[:40], ', '.join(short(a) for a in c[2])))
        walk(c[4], ind, cnt, all_ops)
    elif t == 'app':
        print(pad + 'JUMP ' + short(c[2]))
    elif t == 'ite':
        cond = c[1]
        if cond[0] == 'prim' and cond[1] == 'not':
            cnt['not'] = cnt.get('not', 0) + 1
        print(pad + 'ite ' + short(cond))
        walk(c[2], ind + 1, cnt, all_ops)
        print(pad + 'else')
        walk(c[3], ind + 1, cnt, all_ops)
    else:
        print(pad + t)


def main(argv):
    if len(argv) < 2 or argv[1].startswith('-'):
        print(__doc__)
        return 2
    spec = importlib.util.spec_from_file_location('llvm2s1', os.path.join(HERE, 'llvm2s1.py'))
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    # row 801 stage 3: T's later flags pass through by the same names T's command line uses (absent = T's default, so every
    # earlier invocation translates exactly as before)
    prog, info, _ = T.translate(open(argv[1]).read(), layer='--layer' in argv, nodefault='--no-default' in argv,
                                movechk='--movechk' in argv, movechk_join='--movechk-join' in argv,
                                capvar='--cap-var' in argv, framecap='--frame-cap' in argv,
                                poison_join='--poison-join' in argv, movechk_formed='--movechk-formed' in argv,
                                heapcap='--heap-cap' in argv, outtag='--out-tag' in argv, gepchain='--gep-chain' in argv,
                                # row 827 (the W twin's stage 3): T's --in-tag K and --ret-heap, parsed as T's own main parses them
                                intag=int(argv[argv.index('--in-tag') + 1]) if '--in-tag' in argv else 0,
                                retheap='--ret-heap' in argv)
    print('labels:', list(enumerate(info['labels'])))
    print('layout:', [n for _, n in info['layout']])
    entry = prog
    while entry[0] in ('letOp', 'letE'):
        entry = entry[4] if entry[0] == 'letOp' else entry[3]
    print('ENTRY JUMP', short(entry[2]))
    body, n, cnt = entry[1][3], 0, {}
    while body[0] == 'ite' and body[1][0] == 'prim' and body[1][1] == 'eq':
        print('=== block %d (%s)' % (n, info['labels'][n] if n < len(info['labels']) else '?'))
        walk(body[2], 1, cnt, '--all-ops' in argv)
        body, n = body[3], n + 1
    print('=== default (block %d)' % n)
    walk(body, 1, cnt, '--all-ops' in argv)
    print('SUMMARY blocks=%d loads=%d stores=%d m=%d not_conditions=%d' % (
        n + 1, cnt.get('load', 0), cnt.get('store', 0), cnt.get('m', 0), cnt.get('not', 0)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
