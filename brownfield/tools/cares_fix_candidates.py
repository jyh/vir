#!/usr/bin/env python3
"""cares_fix_candidates.py — STATUS-vir row 761 (DESIGN-CARES-AGENT-FIX): AGENT-WRITTEN fixes for c-ares CVE-2016-5180, measured
before one is chosen. The square's packet part 1 asks for an agent-written diff; both packets carried upstream's. Each candidate is
a patch to the 1.11.0 count (object-CARES/cares_count.c), applied by exact replacement (each `old` must occur ONCE, refused
otherwise); the writer is unchanged (the 1.11.0 writer, cares_encode.c, as row 708's harness).

usage: python3 -I tools/cares_fix_candidates.py OUTDIR [--no-t] [--only ID,ID]   (run from brownfield/; OUTDIR must not exist)

Per candidate, over row 708's census population (tools/cares_native.py's `names()`, 5,471 names):
  diff:    the candidate's unified diff against cares_count.c (written to OUTDIR/<id>/cares_count.diff; its +/- line counts printed);
  native:  clang -O0 + AddressSanitizer, the room EXACTLY the candidate's size (tools/cares_native.py's driver): the ASan report
           count; per name, the class against p2 (1.12.0) and against p1 (1.11.0) by cares_native's `klass` on what the caller
           sees (the return and the bytes written); the room's SLACK (size - bytes written) over the names the writer finishes,
           split by whether the name ends in an UNESCAPED '.' (the count's own `*(p - 1) == '.'` case);
  T:       intake (T's layer + no-default + movechk translation of the candidate's .O0.ll, by CMD.txt's recipe: ACCEPTED or the
           refusal), then T's interpreter on every name: faults, and disagreements with native (cares_native's `agree`).
Controls, the same report: p1 (cares_count.c) and p2 (cares_size_fixed.c). Nothing here is a proof; it is the measurement a
design note chooses from. LIMITS: the census population only (names under 70 bytes); the writer is 1.11.0's (ERRATUM E1)."""
import difflib
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import cares_native as N   # noqa: E402
import cares_xm_native as X   # noqa: E402

obj = X.obj
OLD_IF = "  if (*name && *(p - 1) != '.')"
CANDIDATES = [
    ('A1', 'reserve the last label\'s length byte for every non-empty name (one spare byte when the name ends in a real \'.\')',
     [(OLD_IF, '  if (*name)')]),
    ('A2', 'a final \'.\' ends the name only when it is not the second byte of an escape pair',
     [('  const char *p;\n', '  const char *p;\n  int esc = 0;\n'),
      ("      if (*p == '\\\\' && *(p + 1) != 0)\n        p++;\n",
       "      esc = (*p == '\\\\' && *(p + 1) != 0);\n      if (esc)\n        p++;\n"),
      (OLD_IF, "  if (*name && (*(p - 1) != '.' || esc))")]),
    ('A3', 'a final \'.\' preceded by a backslash is escaped (looks back one byte: an escaped BACKSLASH before a real \'.\' reads as an escape)',
     [(OLD_IF, "  if (*name && (*(p - 1) != '.' || (p - name >= 2 && *(p - 2) == '\\\\')))")]),
]


def ends_plain_dot(nm):
    return bool(nm) and nm[-1] == 46 and not N.ends_esc(nm)


def report(tag, pop, outs, mo):
    faults = sum(1 for o, _ in outs if o[0] == 'FAULT')
    other = sum(1 for o, _ in outs if o[0] not in ('FAULT', 'DONE'))
    c2, c1 = {}, {}
    for nm, (o, _), m in zip(pop, outs, mo):
        b = 'bug' if N.ends_esc(nm) else 'off'
        k2, k1 = (N.klass(m[1][0], o), b), (N.klass(m[0][0], o), b)
        c2[k2] = c2.get(k2, 0) + 1
        c1[k1] = c1.get(k1, 0) + 1
    slack = {}
    for nm, (o, size) in zip(pop, outs):
        if o[0] == 'DONE' and o[1] >= 0:
            k = ('dot' if ends_plain_dot(nm) else 'other', size - o[1])
            slack[k] = slack.get(k, 0) + 1
        elif o[0] == 'DONE':
            slack[('writer -1', None)] = slack.get(('writer -1', None), 0) + 1
    print('  %s: FAULT %d, other %d' % (tag, faults, other))
    print('    vs p2: %s' % ', '.join('%s/%s %d' % (k[0], k[1], v) for k, v in sorted(c2.items())))
    print('    vs p1: %s' % ', '.join('%s/%s %d' % (k[0], k[1], v) for k, v in sorted(c1.items())))
    print('    slack (size - bytes written): %s' % ', '.join('%s:%s %d' % (k[0], k[1], v) for k, v in
                                                            sorted(slack.items(), key=lambda kv: (kv[0][0], kv[0][1] or 0))))
    return faults + other


def ir(src_dir, base):
    ll = os.path.join(src_dir, base + '.O0.ll')
    r = subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                        '-fdebug-prefix-map=%s=.' % src_dir, '-o', ll, base + '.c'], capture_output=True, text=True, cwd=src_dir)
    return ll if r.returncode == 0 else None


def main(argv):
    rest = [a for a in argv[1:] if not a.startswith('--')]
    only = argv[argv.index('--only') + 1].split(',') if '--only' in argv else None
    if only:
        rest = [a for a in rest if a != ','.join(only)]
    if len(rest) != 1:
        print(__doc__.split('\n\n')[1], file=sys.stderr)
        return 2
    out = rest[0]
    os.makedirs(out)
    pop = N.names()
    mo = [N.run_model(nm) for nm in pop]
    print('population: %d names; endsEsc %d; ending in an unescaped \'.\' %d' % (
        len(pop), sum(1 for nm in pop if N.ends_esc(nm)), sum(1 for nm in pop if ends_plain_dot(nm))))
    T = None if '--no-t' in argv else X.load_T()
    base_src = open(os.path.join(obj, 'cares_count.c'), encoding='utf-8').read()
    rows = [('p1', None, None, os.path.join(obj, 'cares_count.c'), os.path.join(obj, 'cares_count.O0.ll'), 'cares_count',
             'int cares_count(const char *name)'),
            ('p2', None, None, os.path.join(obj, 'cares_size_fixed.c'), os.path.join(obj, 'cares_size_fixed.O0.ll'),
             'cares_size_fixed', 'size_t cares_size_fixed(const char *name)')]
    for cid, why, edits in CANDIDATES:
        if only and cid not in only:
            continue
        s = base_src
        for old, new in edits:
            if s.count(old) != 1:
                print('%s: REFUSED, %r occurs %d times in cares_count.c' % (cid, old, s.count(old)))
                return 1
            s = s.replace(old, new, 1)
        d = os.path.join(out, cid)
        os.makedirs(d)
        src = os.path.join(d, 'cares_count.c')
        with open(src, 'x', encoding='utf-8') as f:
            f.write(s)
        df = ''.join(difflib.unified_diff(base_src.splitlines(True), s.splitlines(True), 'a/cares_count.c', 'b/cares_count.c'))
        with open(os.path.join(d, 'cares_count.diff'), 'x', encoding='utf-8') as f:
            f.write(df)
        plus = sum(1 for l in df.split('\n') if l.startswith('+') and not l.startswith('+++'))
        minus = sum(1 for l in df.split('\n') if l.startswith('-') and not l.startswith('---'))
        print('%s: %s\n  diff: -%d +%d lines (%s/cares_count.diff)' % (cid, why, minus, plus, cid))
        rows.append((cid, why, d, src, ir(d, 'cares_count'), 'cares_count', 'int cares_count(const char *name)'))
    bad = 0
    for cid, why, d, src, ll, fn, decl in rows:
        dd = d or os.path.join(out, cid)
        os.makedirs(dd, exist_ok=True)
        print('== %s' % cid)
        exe = N.build(dd, cid, src, fn, decl)
        if not exe:
            bad += 1
            continue
        nat = N.native(exe, pop, dd, cid)
        bad_c = report('native', pop, nat, mo)
        if T is not None:
            if not ll:
                print('  T: no IR (clang failed)')
                bad += 1
                continue
            try:
                tx = N.t_axis(T, ll, pop)
            except Exception as e:   # T's Reject: the intake refuses the candidate
                print('  T intake: REFUSED (%s: %s)' % (type(e).__name__, str(e)[:120]))
                continue
            print('  T intake: ACCEPTED (layer, no-default, movechk)')
            report('T', pop, tx, mo)
            dis = sum(1 for i in range(len(pop)) if not N.agree(nat[i], tx[i], False))
            print('  T disagrees with native on %d of %d' % (dis, len(pop)))
        X.check_rss()
        if cid not in ('p1',):
            bad += bad_c
    print('DONE: %d candidate(s) + 2 controls; faults outside p1: %d' % (len(rows) - 2, bad))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
