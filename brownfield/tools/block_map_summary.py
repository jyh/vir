#!/usr/bin/env python3
"""block_map_summary.py — a stage-3 reader's digest of tools/block_map.py's output (STATUS-vir row 801 stage 3, PLAN-CARES-WHOLE-X86-S3).

usage: python3 -I tools/block_map_summary.py BLOCKMAP.out          (BLOCKMAP.out: block_map.py's stdout, any flags)
       python3 -I tools/block_map_summary.py --selftest

For every block, in block_map's order: each load and store with its (cap, offset[, value]) operands, each non-trivial `ite`
condition, each joined `letE … := ite` (a select or a poison/probe join), and each JUMP as its target and ONLY the state slots it
CHANGES (`x.i:=…`, slot i at tuple position i; an unchanged slot prints nothing). The tuple is split at top-level commas,
counting BOTH `(`…`)` and `[`…`]` as nesting, so `add[x.16, (1,)]` stays one slot. Nothing is interpreted: it is the map,
filtered. --selftest checks the splitter on a planted jump (a bracketed slot must stay whole) and a planted identity jump (it must
print no slot)."""
import re
import sys


def split_top(rest):
    parts, depth, buf = [], 0, ''
    for ch in rest:
        if ch in '([':
            depth += 1
        elif ch in ')]':
            depth -= 1
        if ch == ',' and depth == 0:
            parts.append(buf.strip())
            buf = ''
        else:
            buf += ch
    parts.append(buf.strip())
    return parts


def jump_line(s):
    m = re.match(r'JUMP \(\((\d+),\), (.*)\)$', s)
    if not m:
        return '-> ? ' + s[:120]
    parts = split_top(m.group(2))
    changed = ['x.%d:=%s' % (i + 1, p) for i, p in enumerate(parts) if p != 'x.%d' % (i + 1)]
    return '-> %s %s' % (m.group(1), ' '.join(changed))


def summarise(text):
    out, cur = [], None
    for line in text.split('\n'):
        if line.startswith('=== '):
            cur = line[4:]
            out.append(cur)
            continue
        if cur is None:
            continue
        s = line.strip()
        if ' load [' in s or ' store [' in s:
            out.append('    ' + re.sub(r'^letOp ', '', s))
        elif s.startswith('ite ') and not s.startswith('ite (True'):
            out.append('    ' + s)
        elif s.startswith('letE') and s.endswith(':= ite'):
            out.append('    ' + s)
        elif s.startswith('JUMP '):
            out.append('    ' + jump_line(s))
    return '\n'.join(out)


def selftest():
    ok = True
    a = jump_line('JUMP ((52,), x.1, add[add[x.2, (1,)], (4,)], x.3)')
    if a != '-> 52 x.2:=add[add[x.2, (1,)], (4,)]':
        print('S1 FAIL (a bracketed slot was split):', a)
        ok = False
    b = jump_line('JUMP ((7,), x.1, x.2, x.3)')
    if b != '-> 7 ':
        print('S2 FAIL (an identity jump printed a slot):', repr(b))
        ok = False
    print('selftest: %s' % ('2 of 2 pass' if ok else 'FAILED'))
    return 0 if ok else 1


if __name__ == '__main__':
    if sys.argv[1:] == ['--selftest']:
        sys.exit(selftest())
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(2)
    print(summarise(open(sys.argv[1], encoding='utf-8').read()))
