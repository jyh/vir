#!/usr/bin/env python3
"""block_tree.py — STATUS-vir row 827: T's blocks printed WHOLE, a joined letE's bound code walked too (block_map.py prints
`letE x := ite` and stops there, so a dispatch's arms, their loads and their indices are not on its page).

usage: python3 -I tools/block_tree.py NAME TAG ...     (any cwd; NAME registered in tools/cut_planner.py's EXTRA or PRICED)

The term is cut_planner.build's, refused unless T regenerates the registered TL file byte for byte (CP1); the blocks are
cut_planner.blocks_of's (exact `eq[x.0, (k,)]` tests, refused on a count mismatch). A `.m` op prints its op tuple, cut at 60
characters. Read only: it runs no Lean and scores nothing.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def walk(c, ind, short, out):
    t, pad = c[0], '  ' * ind
    if t == 'ret':
        out.append(pad + 'ret ' + short(c[1]))
    elif t == 'letE':
        if c[1][0] == 'ret':
            out.append(pad + 'letE %s := %s' % (c[2], short(c[1][1])))
        else:
            out.append(pad + 'letE %s :=' % c[2])
            walk(c[1], ind + 2, short, out)
        walk(c[3], ind, short, out)
    elif t == 'letOp':
        op = c[1]
        out.append(pad + 'letOp %s %s [%s]' % (c[3], op if isinstance(op, str) else 'm:' + repr(op[1:])[:60],
                                                ', '.join(short(a) for a in c[2])))
        walk(c[4], ind, short, out)
    elif t == 'app':
        out.append(pad + 'JUMP ' + short(c[2]))
    elif t == 'ite':
        out.append(pad + 'ite ' + short(c[1]))
        walk(c[2], ind + 1, short, out)
        out.append(pad + 'else')
        walk(c[3], ind + 1, short, out)
    else:
        out.append(pad + t)


def main(argv):
    if len(argv) < 3 or argv[1].startswith('-'):
        print(__doc__)
        return 2
    CP, BM = load('cut_planner'), load('block_map')
    reg = [p for p in list(CP.EXTRA) + list(getattr(CP, 'PRICED', [])) if p[0] == argv[1]]   # row 916: PRICED beside EXTRA
    if not reg:
        print('REFUSED: %s is not registered in cut_planner.EXTRA or PRICED' % argv[1])
        return 5
    name, ll, flags, tl = reg[0]
    prog, info, same, n, sha, lname = CP.build(name, ll, flags, tl)
    if not same:
        print('REFUSED: T does not regenerate %s byte for byte (CP1)' % tl)
        return 5
    blocks = CP.blocks_of(prog, info)
    print('%s: T %s %s; CP1 IDENTICAL to %s (%d B sha256/12=%s); %d blocks' % (
        name, ll, ' '.join(CP.flag_argv(flags)), tl, n, sha, len(blocks)))
    for a in argv[2:]:
        k, lab, body = blocks[int(a)]
        out = []
        walk(body, 1, BM.short, out)
        print('=== block %d (%s)' % (k, lab))
        print('\n'.join(out))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
