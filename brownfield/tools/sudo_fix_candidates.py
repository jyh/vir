#!/usr/bin/env python3
"""sudo_fix_candidates.py — STATUS-vir row 763 (DESIGN-SUDO-AGENT-FIX): AGENT-WRITTEN fixes for sudo CVE-2021-3156 in its D6
form, measured before one is chosen. Upstream's verified hunk adds `from[1] != '\\0'` to the escape test AND two room checks that
return NULL. Each candidate is a patch to p1 (object-SUDO/unescape_packed.c, SUDO_1_9_5p1), applied by exact replacement (each
`old` must occur ONCE, refused otherwise).

usage: python3 -I tools/sudo_fix_candidates.py OUTDIR [--no-t]   (run from brownfield/; OUTDIR must not exist)

Populations and axes are tools/sudo_item5.py's own (A: row 552's population; B: A's inputs with more of sudo's memory after
from): natively (clang -O0 + ASan, the blocks exactly their sizes) for p1, p2 and each candidate; T's intake and interpreter for
each candidate (sudo_item5's flags; D = 0 not run, as there). Per case, the case's CLASS by item 5's own predicates:
  IN     no argument hitsBug and |S| <= D (item 5's domain);
  BUG    some argument hitsBug (a lone trailing backslash);
  SHORT  no argument hitsBug and |S| > D (the caller sized user_args short: sudo's set_cmnd never does, a caller might);
and the candidate's outcome against p2 and against p1 (sudo_item5's `klass`: EQ, DIFF, FIX, BOTH, BREAK), all three NATIVE.
Nothing here is a proof; it is what a design note chooses from."""
import difflib
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import sudo_item5 as S   # noqa: E402

OBJ = 'object-SUDO'
OLD_TEST = "\t\t\tif (from[0] == '\\\\' && !isspace((unsigned char)from[1]))\n"
CANDIDATES = [
    ('B1', 'a backslash escapes the next byte only when there is one (upstream\'s escape test alone, no room checks)',
     [(OLD_TEST, "\t\t\tif (from[0] == '\\\\' && from[1] != '\\0' && !isspace((unsigned char)from[1]))\n")]),
]


def cls(fb, k, D):
    args = S.args_of(fb, k)
    if any(S.hitsBug(a) for a in args):
        return 'BUG'
    return 'IN' if len(S.N.joinS(fb, k)) <= D else 'SHORT'


def report(tag, pop, outs, ref, name):
    c = {}
    for (k, D, fb), o, r in zip(pop, outs, ref):
        key = (cls(fb, k, D), S.klass(r, o))
        c[key] = c.get(key, 0) + 1
    print('    %s vs %s: %s' % (tag, name, ', '.join('%s/%s %d' % (a, b, v) for (a, b), v in sorted(c.items()))))


def main(argv):
    rest = [a for a in argv[1:] if not a.startswith('--')]
    if len(rest) != 1:
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        return 2
    out = rest[0]
    os.makedirs(out)
    base = open(os.path.join(OBJ, 'unescape_packed.c'), encoding='utf-8').read()
    T = None if '--no-t' in argv else S.load_T()
    for pname, pop in S.populations():
        cc = {}
        for k, D, fb in pop:
            cc[cls(fb, k, D)] = cc.get(cls(fb, k, D), 0) + 1
        print('population %s: %d cases; %s' % (pname, len(pop), ', '.join('%s %d' % kv for kv in sorted(cc.items()))))
    rows = [('p1', os.path.join(OBJ, 'unescape_packed.c'), None), ('p2', os.path.join(OBJ, 'unescape_packed_fixed.c'), None)]
    for cid, why, edits in CANDIDATES:
        s = base
        for old, new in edits:
            if s.count(old) != 1:
                print('%s: REFUSED, %r occurs %d times' % (cid, old, s.count(old)))
                return 1
            s = s.replace(old, new, 1)
        d = os.path.join(out, cid)
        os.makedirs(d)
        src = os.path.join(d, 'unescape_packed.c')
        with open(src, 'x', encoding='utf-8') as f:
            f.write(s)
        df = ''.join(difflib.unified_diff(base.splitlines(True), s.splitlines(True), 'a/unescape_packed.c', 'b/unescape_packed.c'))
        with open(os.path.join(d, 'unescape_packed.diff'), 'x', encoding='utf-8') as f:
            f.write(df)
        print('%s: %s\n  diff: -%d +%d lines' % (cid, why, sum(1 for l in df.split('\n') if l.startswith('-') and not l.startswith('---')),
                                             sum(1 for l in df.split('\n') if l.startswith('+') and not l.startswith('+++'))))
        ll = os.path.join(d, 'unescape_packed.O0.ll')
        r = subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                            '-fdebug-prefix-map=%s=.' % d, '-o', ll, 'unescape_packed.c'], capture_output=True, text=True, cwd=d)
        rows.append((cid, src, ll if r.returncode == 0 else None))
    for pname, pop in S.populations():
        print('== population %s' % pname)
        nat = {}
        for cid, src, ll in rows:
            dd = os.path.join(out, '%s-%s' % (pname, cid))
            os.makedirs(dd)
            exe = S.build(dd, cid, src)
            nat[cid] = S.native(exe, pop, dd, cid) if exe else None
            print('  %s: native FAULT %d of %d' % (cid, sum(1 for o in nat[cid] if o[0] == 'FAULT'), len(pop)))
        for cid, src, ll in rows[2:]:
            report(cid, pop, nat[cid], nat['p2'], 'p2')
            report(cid, pop, nat[cid], nat['p1'], 'p1')
            if T is not None and ll:
                try:
                    tx = S.t_axis(T, ll, pop)
                except Exception as e:
                    print('    %s T intake: REFUSED (%s: %s)' % (cid, type(e).__name__, str(e)[:100]))
                    continue
                ran = [i for i, o in enumerate(tx) if o is not None]
                dis = sum(1 for i in ran if not S.agree(nat[cid][i], tx[i], False))
                print('    %s T: ACCEPTED; ran %d (D = 0 skipped); FAULT %d; disagrees with native on %d' % (
                    cid, len(ran), sum(1 for i in ran if tx[i][0] == 'FAULT'), dis))
        report('p1', pop, nat['p1'], nat['p2'], 'p2')
        S.check_rss()
    print('DONE')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
