#!/usr/bin/env python3
"""layout_at.py RUNNER.c LOG: is the layout of S4At.layS (s4/RouterAt.lean) the start state of run_router.c? (AT5)
The same for run.c and S4D.layD (s4/DeflateAt.lean), whose line is `S4-DAT-LAYOUT` (DA4 of PREDICTIONS-S4-DEFLATE-AT.md): RUNNER.c is
taken for run.c if it has a loop head HH.
The C side is read from the file's #define lines, evaluated as C integer expressions; ENV and STACK have their full room, as in the run
of S4-ROUTER-RUN.tsv. The Lean side is the one `S4-AT-LAYOUT` line of LOG, printed by Lean from the definitions the theorems use.
Prints each field; exit 0 only if all are equal: eleven for run_router.c, twelve for run.c."""
import re, sys

src = open(sys.argv[1], encoding='utf-8').read()
src = re.sub(r'/\*.*?\*/', '', src, flags=re.S)
defs = dict(re.findall(r'^#define (\w+)[ \t]+([^\n]+?)[ \t]*$', src, flags=re.M))


def val(e, seen=()):
    """the value of a #define made of integers, +, -, *, parentheses and other such names"""
    def name(m):
        n = m.group(0)
        assert n in defs and n not in seen, n
        return f'({val(defs[n], seen + (n,))})'
    e = re.sub(r'\b[A-Za-z_]\w*\b', name, re.sub(r'\b(0x[0-9a-fA-F]+|\d+)ull\b', lambda m: str(int(m.group(1), 0)), e))
    e = re.sub(r'\b0x[0-9a-fA-F]+\b', lambda m: str(int(m.group(0), 16)), e)
    assert re.fullmatch(r'[\d+\-* ()]+', e), e
    return eval(e)  # digits, + - * and parentheses only


ROOM = val('ROOM')
loop = 'HH' in defs                                                                                    # run.c, with its driver loop
words = re.search(r'at\(BUF, (\d+)\)' if loop else                                                     # the bytes mapped at BUF
                  r'for \(uint64_t i = 0; i < (\d+); i\+\+\) if \(W\(BUF \+ 8 \* i\) != PAT\)', src)     # BUF's declared words
c = {
    'base': val('BASE'), 'env0': val('ENV0'), 'envTop': val('ENVLO + ROOM'), 'envLo': val('ENV0') - (ROOM - 16),
    'rsp0': val('RSP0'), 'stkLo': val('RSP0') - (ROOM - 8), 'buf': val('BUF'), 'bufN': int(words.group(1)) // (8 if loop else 1),
    'cb': val('CB'), 'region': val('REGION'), **({'H': val('HH'), 'X': val('XX')} if loop else {'cells': val('CELLS')}),
}
TAG = 'S4-DAT-LAYOUT' if loop else 'S4-AT-LAYOUT'
lines = [l for l in open(sys.argv[2], encoding='utf-8') if l.startswith(TAG + ' ')]
assert len(lines) == 1, f'{len(lines)} layout lines'
lean = {k: int(v) for k, v in (f.split('=') for f in lines[0].split()[1:])}
assert set(lean) == set(c), set(lean) ^ set(c)
bad = [k for k in c if c[k] != lean[k]]
for k in c:
    print(f'{k:7} {c[k]:#x} {"=" if k not in bad else "DIFFERS from Lean " + hex(lean[k])}')
print(f'{TAG} {len(c) - len(bad)} of {len(c)} equal' + (f'; differ: {" ".join(bad)}' if bad else ''))
sys.exit(1 if bad else 0)
