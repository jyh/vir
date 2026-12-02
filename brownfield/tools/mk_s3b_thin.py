#!/usr/bin/env python3
"""mk_s3b_thin.py — STATUS-vir row 579: S3's B variants for crc32's x86 edge, over the THIN B chain (row 578), never by hand.

usage: python3 -I tools/mk_s3b_thin.py --plan     (run from brownfield/; prints the classification and the rewrites, writes nothing)
       python3 -I tools/mk_s3b_thin.py            (writes Brownfield/S3T/<M>.lean, opened 'x')

Row 578's generator kept 60 VIRC declarations in namespace VIRC.B. S3 sits in `namespace S3` with `open VIRC`, so the nested-
namespace shadowing does not reach it: an `open VIRC.B` beside `open VIRC` would make every kept short name AMBIGUOUS. Here:
  1. KEPT (S3) = row 578's rule over the 18 modules of S3.Proved's closure, seeded on the ORIGINAL judgement names and the thin
     chain's 60 kept names (re-derived by running mk_s2b_thin.py --plan --all; no typed list).
  2. Output for each module with a kept declaration: the original with every non-kept declaration deleted; the judgement
     renames (HasType₂ → HasTypeB, …); `namespace S3` → `namespace S3.B`, so a kept S3 name shadows S3.<name> and every other S3
     name reaches S3.<name> as before; and, ONLY in kept text, every identifier token that is a kept VIRC name `k`, or begins
     with `k.`, or is `VIRC.k…`, rewritten to `VIRC.B.k…` (fully qualified, so no namespace walk is involved). A token that
     begins with `.` (field or constructor notation) is never rewritten: it resolves by the B type of its receiver.
  3. Imports: the original module, the thin VIRC module of each VIRC chain module in its transitive closure, and the thin S3
     module of each S3 module with keeps in its transitive closure.
  FLAGS (printed, never repaired): F1 a kept S3 `X.y` whose prefix X is not kept; F2 a dot use `.y` of such a name.
REFUSES on: an unparsed column-0 line, a mutual block partly kept, a surviving old judgement name in a written file.
"""
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mk_s2b_thin as G   # noqa: E402

# S3's extra column-0 shapes, added here so the pinned row-578 generator is not edited (each is never a declaration)
G.CMD = re.compile(r'^(import|namespace|end|section|open|variable|mutual|set_option|universe|#|attribute|local|example)\b|^--')
S3MODS = ['Cross3', 'Frame', 'Lower3', 'ModRep', 'Need3', 'NoFault', 'Place3', 'Proved', 'Rel3', 'Sem3', 'Sim3', 'SimApp',
          'SimChk', 'SimLet', 'SimMop', 'SimRet', 'Step3', 'Top3']
VIRC_THIN = ['Sim2', 'S2', 'NoOvf', 'Compose', 'NoOvfSrc']
ORIG_SEEDS = ['HasType₂', 'HasTypeA₂', 'HasTypeL₂', 'inferA_sound', 'inferT_sound']
TOK = re.compile(r"[A-Za-z_Ͱ-Ͽἀ-῿][\w'.!?₀-₉]*")


def kept_virc():
    out = subprocess.run([sys.executable, '-I', 'tools/mk_s2b_thin.py', '--plan', '--all'], capture_output=True, text=True)
    if out.returncode != 0:
        raise SystemExit('row-578 generator plan failed rc %d' % out.returncode)
    ks = [ln.split()[3] for ln in out.stdout.splitlines() if ln.startswith('ALL ') and ln.split()[4] == '1']
    if not ks:
        raise SystemExit('row-578 generator printed no ALL lines')
    return ks


def imports_of(path):
    return [ln.split()[1] for ln in open(path, encoding='utf-8') if ln.startswith('import ')]


def closure(mod, seen=None):
    """Transitive imports among S3.* and VIRC.* (paths under ../s3 and ../compiler)."""
    seen = set() if seen is None else seen
    for root in ('../s3', '../compiler'):
        p = os.path.join(root, mod.replace('.', '/') + '.lean')
        if os.path.exists(p):
            for i in imports_of(p):
                if i not in seen and (i.startswith('S3.') or i.startswith('VIRC.')):
                    seen.add(i)
                    closure(i, seen)
            break
    return seen


def s3_full(items):
    out, stack = [], []
    for kind, name, t in items:
        full = None
        if kind == 'cmd' and name == 'namespace':
            stack.append(t.split()[1])
        elif kind == 'cmd' and name == 'end' and len(t.split()) > 1 and stack and t.split()[1] == stack[-1]:
            stack.pop()
        elif kind.startswith('decl:'):
            full = '.'.join([s for s in stack if s != 'S3'] + [name])
        out.append((kind, name, t, full))
    return out


def rewrite(text, kv):
    """Kept VIRC names → VIRC.B.<…>, token by token, in code only (comments untouched). Returns (text, {name: n})."""
    counts = {}
    longest = sorted(kv, key=len, reverse=True)

    def sub_code(code):
        def rep(m):
            tok = m.group(0)
            if m.start() > 0 and code[m.start() - 1] == '.':
                return tok
            bare = tok[5:] if tok.startswith('VIRC.') and not tok.startswith('VIRC.B.') else tok
            for k in longest:
                if bare == k or bare.startswith(k + '.'):
                    counts[k] = counts.get(k, 0) + 1
                    return 'VIRC.B.' + bare
            return tok
        return TOK.sub(rep, code)

    out, depth, j, start = [], 0, 0, 0
    while j < len(text):                      # split into code / comment spans; rewrite code spans only
        if depth == 0 and text.startswith('--', j):
            out.append(sub_code(text[start:j]))
            k = text.find('\n', j)
            k = len(text) if k < 0 else k
            out.append(text[j:k])
            j = start = k
            continue
        if text.startswith('/-', j):
            if depth == 0:
                out.append(sub_code(text[start:j]))
                start = j
            depth += 1
            j += 2
            continue
        if depth > 0 and text.startswith('-/', j):
            depth -= 1
            j += 2
            if depth == 0:
                out.append(text[start:j])
                start = j
            continue
        j += 1
    out.append(sub_code(text[start:]) if depth == 0 else text[start:])
    return ''.join(out), counts


def main():
    plan = '--plan' in sys.argv
    kv = kept_virc()
    seeds = ORIG_SEEDS + kv
    decls, units_by, srcs = [], {}, {}
    for m in S3MODS:
        src = open('../s3/S3/%s.lean' % m, encoding='utf-8').read()
        srcs[m] = src
        units = G.group(s3_full(G.split_items(src, m)))
        units_by[m] = units
        for uk, members, t in units:
            for kind, name, mt, full in members:
                if full is not None:
                    decls.append((m, kind, full, mt))
    shadow = sorted({d[2] for d in decls} & set(kv))
    kept, why = set(), {}
    changed = True
    while changed:
        changed = False
        for m, kind, full, t in decls:
            if full in kept:
                continue
            s = G.strip_comments(t)
            probe = G.statement(s, full.split('.')[-1]) if kind in ('decl:theorem', 'decl:lemma') else s
            r = next((x for x in seeds if G.mentions(probe, x)), None) or \
                next((x for x in sorted(kept) if x != full and G.mentions(probe, x)), None)
            if r:
                kept.add(full)
                why[full] = r
                changed = True
        for m in S3MODS:
            for uk, members, t in units_by[m]:
                if uk == 'mutual' and any(x[3] in kept for x in members):
                    for x in members:
                        if x[3] not in kept:
                            kept.add(x[3])
                            why[x[3]] = 'MUTUAL'
                            changed = True
    mods = [m for m in S3MODS if any(d[0] == m and d[2] in kept for d in decls)]
    f1 = [(d[0], d[2]) for d in decls if d[2] in kept and '.' in d[2] and d[2].rsplit('.', 1)[0] not in kept]
    loose = {k.rsplit('.', 1)[1]: k for k in kept if '.' in k and k.rsplit('.', 1)[0] not in kept}
    f2 = []
    for d in decls:
        if d[2] in kept:
            for short, k in loose.items():
                n = len(re.findall(r"(?<=[\w'?!₀-₉)\]])\." + re.escape(short) + r"(?![\w'.!?₀-₉])", d[3]))
                if n:
                    f2.append((d[0], d[2], k, n))
    print('row-578 kept VIRC names: %d; S3 names equal to one: %d %s' % (len(kv), len(shadow), shadow))
    tot_rw = {}
    for m in S3MODS:
        ds = [d for d in decls if d[0] == m]
        kd = [d for d in ds if d[2] in kept]
        if not kd:
            continue
        print('%-8s decls=%3d kept=%2d kept-bytes=%6d' % (m, len(ds), len(kd), sum(len(d[3].encode()) for d in kd)))
        for d in kd:
            _, c = rewrite(d[3], kv)
            for k, n in c.items():
                tot_rw[k] = tot_rw.get(k, 0) + n
            print('    KEEP %-8s %-24s %-14s rewrites=%d %s' % (d[1][5:], d[2], why[d[2]], sum(c.values()),
                                                                 ' '.join('%s:%d' % kn for kn in sorted(c.items()))))
    print('TOTAL kept=%d in %d modules; VIRC.B rewrites=%d over %d names' % (len(kept), len(mods), sum(tot_rw.values()), len(tot_rw)))
    print('F1 %d %s' % (len(f1), f1))
    print('F2 %d %s' % (len(f2), f2))
    clos = {m: closure('S3.' + m) for m in mods}
    for m in mods:
        th = ['Brownfield.S2B.%sT' % v for v in VIRC_THIN if 'VIRC.' + v in clos[m]]
        th += ['Brownfield.S3T.%s' % x for x in mods if x != m and 'S3.' + x in clos[m]]
        print('IMPORTS %-8s S3.%s + %s' % (m, m, ' '.join(th)))
    if plan:
        return 0
    os.makedirs('Brownfield/S3T', exist_ok=True)
    for m in mods:
        out = []
        for uk, members, t in units_by[m]:
            if uk == 'other':
                kind, name, _, _ = members[0]
                if kind == 'cmd' and name == 'namespace' and t.split()[:2] == ['namespace', 'S3']:
                    t = t.replace('namespace S3', 'namespace S3.B', 1)
                elif kind == 'cmd' and name == 'end' and t.split()[:2] == ['end', 'S3']:
                    t = t.replace('end S3', 'end S3.B', 1)
                out.append(t)
            elif any(x[3] in kept for x in members):
                if uk == 'mutual' and not all(x[3] in kept for x in members):
                    raise SystemExit('%s: mutual block partly kept' % m)
                out.append(rewrite(t, kv)[0])
        s = G.rename(''.join(out))
        th = ['Brownfield.S2B.%sT' % v for v in VIRC_THIN if 'VIRC.' + v in clos[m]]
        th += ['Brownfield.S3T.%s' % x for x in mods if x != m and 'S3.' + x in clos[m]]
        fi = s.index('\nimport ') + 1 if not s.startswith('import ') else 0
        s = s[:fi] + 'import S3.%s\n' % m + ''.join('import %s\n' % x for x in th) + s[fi:]
        hdr = ('/- GENERATED by brownfield/tools/mk_s3b_thin.py from s3/S3/%s.lean (STATUS-vir row 579). Do not edit; regenerate.\n'
               '   S3\'s declarations over the THIN B chain only, in namespace S3.B; everything else is the original, imported. -/\n' % m)
        dst = 'Brownfield/S3T/%s.lean' % m
        with open(dst, 'x', encoding='utf-8') as fh:
            fh.write(hdr + s)
        print('wrote %s (%d lines, %d B)' % (dst, (hdr + s).count('\n'), len((hdr + s).encode())))
    return 0


if __name__ == '__main__':
    sys.exit(main())
