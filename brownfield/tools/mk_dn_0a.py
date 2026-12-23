#!/usr/bin/env python3
"""mk_dn_0a.py — STATUS-vir row 838 stage 0a: the entry probe of musl __dn_expand's two HARDENED terms (PRICE-MUSL-DNEXPAND §4
step 3 begins), in mk_cares_whole_0a.py's form, GENERATED so nothing in it is typed:
- the terms: T's output for object-MUSL/dn_expand.O0.ll (v1.1.1, CVE-2014-3484) and dn_expand_fixed.O0.ll (v1.1.2), each musl's
  text under D1, at the c-ares whole's hardened intake (cut_planner EXTRA `cares_whole_j`'s flags, read from cut_planner) + the
  four musl rules `--one-region base:end,src --ptr-eq --int-phi --live-load` (rows 836-837), refused unless T regenerates
  Brownfield/TL_dn_expand_mcvj.lean and TL_dn_expand_fixed_mcvj.lean byte for byte;
- Γ₀'s size k: T's own info['capvar'] for each term; the control is `Tm.wfB (k - 1)`;
- the instance: the native census's targeted case T7 (object-MUSL/dn_census.py, imported, not copied): end = the message's length,
  src and space as the case gives them, in the order of the TL file's own `def` line.
B1 is an ASSUMED contract (the TL header's ONE-REGION note): end and src enter as offsets into base's region, and the caller
guarantees 0 <= each offset <= base's length. T checks none of it; the instance satisfies it (0 <= src <= end = the length).
usage: python3 -I tools/mk_dn_0a.py OUT.lean    (OUT must not exist)"""
import hashlib
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
MUSL = dict(oneregion='base:end,src', ptreq=True, intphi=True, liveload=True)
MUSL_ARGV = '--one-region base:end,src --ptr-eq --int-phi --live-load'
CASE = 'T7'
TERMS = [('v1', 'object-MUSL/dn_expand.O0.ll', 'dn_expand_mcvj', 'v1.1.1 (CVE-2014-3484)'),
         ('v2', 'object-MUSL/dn_expand_fixed.O0.ll', 'dn_expand_fixed_mcvj', 'v1.1.2 (the fix)')]


def load(path, name, argv=None):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def main(argv):
    CP = load(os.path.join(HERE, 'cut_planner.py'), 'cut_planner')
    hard = [p for p in CP.EXTRA if p[0] == 'cares_whole_j'][0][2]
    flags = dict(hard, **MUSL)
    hard_argv = ' '.join(CP.FLAG_ARGV[f] for f, v in hard.items() if v)
    T = load(os.path.join(HERE, 'llvm2s1.py'), 'T')
    dnc = load(os.path.join(ROOT, 'object-MUSL', 'dn_census.py'), 'dn_census', ['dn_census.py', '-'])
    case = [c for c in dnc.TARGETED if c[0].split(' ')[0] == CASE]
    if len(case) != 1:
        sys.exit('REFUSED: census case %s found %d times' % (CASE, len(case)))
    cname, msg, src, space = case[0]
    inst = dict(end=len(msg), src=src, space=space)
    if not 0 <= inst['src'] <= inst['end']:
        sys.exit('REFUSED: the instance breaks B1\'s contract (0 <= src <= end)')
    ks, notes, params = {}, [], None
    for tag, ll, lname, _ in TERMS:
        prog, info, _t = T.translate(open(os.path.join(ROOT, ll)).read(), **flags)
        tl = os.path.join(ROOT, 'Brownfield', 'TL_%s.lean' % lname)
        want = open(tl, 'rb').read()
        if T.lean_file(prog, info, lname).encode('utf-8') != want:
            sys.exit('REFUSED: T does not regenerate %s' % tl)
        m = re.search(r'^def %s ((?:\(ARG_\w+ : Int\) ?)+): Code :=$' % re.escape(lname), want.decode('utf-8'), re.M)
        if not m:
            sys.exit('REFUSED: %s has no Int-parameter def line' % lname)
        ps = re.findall(r'\(ARG_(\w+) : Int\)', m.group(1))
        if sorted(ps) != sorted(inst) or (params is not None and ps != params):
            sys.exit('REFUSED: %s takes %s, the instance names %s' % (lname, ps, sorted(inst)))
        params = ps
        ks[tag] = (len(info['capvar']), ', '.join('CAP_' + c[4:] for c in reversed(info['capvar'])))
        notes.append('TL_%s IDENTICAL (%d B sha256/12=%s) k=%d' % (lname, len(want), hashlib.sha256(want).hexdigest()[:12], ks[tag][0]))
    args = ' '.join(str(inst[p]) for p in params)
    binders = ' '.join('ARG_' + p for p in params)   # the TL file's own names: musl's `end` is a Lean keyword
    hdr = '\n'.join('  %s: TL_%s.lean, Γ₀ = [%s] (index 0 first), k = %d.' % (d, ln, ks[t][1], ks[t][0]) for t, _, ln, d in TERMS)
    body = ''
    for tag, _, lname, _ in TERMS:
        k = ks[tag][0]
        body += f'''def e_{tag} ({binders} : Int) : Tm₂ := raiseT ({lname} {binders})

theorem wf_{tag} : Tm.wfB {k} (e_{tag} {args}) = true := by decide +kernel
theorem fn_{tag} : Tm.fnOk (e_{tag} {args}) = true := by decide +kernel
theorem ok2_{tag} : Tm.ok2 (e_{tag} {args}) = true := by decide +kernel

/-- The control: one Γ₀ slot short, the outermost cap variable is unbound. -/
theorem wf_{tag}_short : Tm.wfB {k - 1} (e_{tag} {args}) = false := by decide +kernel

'''
    prints = ''.join('#print axioms Brownfield.DNJ.%s_%s\n' % (t, tag) for tag, _, _, _ in TERMS
                     for t in ('wf', 'fn', 'ok2')) + ''.join('#print axioms Brownfield.DNJ.wf_%s_short\n' % tag for tag, _, _, _ in TERMS)
    out = f'''/-
  STATUS-vir row 838 stage 0a (PREDICTIONS-DN-0A; GENERATED by tools/mk_dn_0a.py, do not edit): the HARDENED terms of musl
  __dn_expand (T: {hard_argv} {MUSL_ARGV}) elaborate and meet compile_x86's source-side tests that do not depend on
  typing, OPEN over Γ₀, at the native census's case {CASE} ({', '.join('%s %d' % (p, inst[p]) for p in params)}): `Tm.wfB k`,
  `Tm.fnOk`, `Tm.ok2`, with the control `Tm.wfB (k - 1)` FALSE. ⊢₂ is not met here (a later stage).
{hdr}
  ASSUMED (B1, T's ONE-REGION rule): end and src point INTO base's region and enter as Int offsets; the caller guarantees
  0 <= each offset <= base's length. T checks none of it. musl's text under D1 (the libc.h include and weak_alias dropped).
-/
import Brownfield.Lift
import Brownfield.TL_dn_expand_mcvj
import Brownfield.TL_dn_expand_fixed_mcvj
import VIRC.Fragment2

namespace Brownfield.DNJ
open VIRC VIRL1 VIRL2

{body}end Brownfield.DNJ

{prints}'''
    with open(argv[1], 'x', encoding='utf-8') as f:
        f.write(out)
    print('wrote %s; instance %s (%s): %s; %s' % (os.path.basename(argv[1]), CASE, cname, args, '; '.join(notes)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
