#!/usr/bin/env python3
"""mk_cares_whole_top.py — STATUS-vir row 801, stage T (PREDICTIONS-CARES-WHOLE-X86-TOP): the TOP BRIDGE of the whole of c-ares
ares_create_query 1.12.0, from the program's entry to row 792's `queryW`, GENERATED, never typed.

usage: python3 -I tools/mk_cares_whole_top.py [--outdir DIR]     (default DIR: this tree; files are opened 'x', never overwritten)

Writes DIR/Brownfield/GreenCaresWholeJTop.lean and DIR/attempts/GreenCaresWholeJTopRed.lean. Every piece is READ:
- the CLOSED entry (`eWj'_eq`'s right-hand side) is tools/splice_entry_cv.py's stdout, and the OPEN entry with the dispatcher
  folded as FatWj (`eWj_eq`'s) is tools/splice_entry.py's, both over TL_cares_whole_mcvj.lean;
- Γ₀'s order (the substitution order of `eWj'`) is the term's CAP-VAR header line;
- each parameter's conversion width is the entry's own `letOp (.m (.ofInt .wN)) [ARG_x]`, cross-checked against sW's binder type
  for the matching slot (GreenCaresWholeJ.lean);
- the claim's hypotheses and its four post values are queryW's statement text (GreenCaresWholeJS4c2.lean) with each
  `s_<param>` replaced by `(BitVec.ofInt N <param>)` (whole-token match; counts printed; no `s_` token may remain);
- the precondition is TWV's Triple precondition text (GreenCaresWholeJ.lean);
- the two closed witnesses carry queryW's two witnesses' hypothesis proofs verbatim, at the probe's instance
  (CaresWholeWjProbe.lean's `eWj d t i r m` in wf_wj) with max_udp_size read from each witness's `s_max_udp_size` argument.
The RED is the green claim's text whole, one change: bufp and buflenp SWAPPED in the instance's arguments (asserted unique).
Refuses (rc 2) on any shape it does not expect."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))   # the brownfield directory
TL = 'Brownfield/TL_cares_whole_mcvj.lean'
GJ = 'Brownfield/GreenCaresWholeJ.lean'
S4 = 'Brownfield/GreenCaresWholeJS4c2.lean'
PROBE = 'Brownfield/CaresWholeWjProbe.lean'
CAPS_ORDER = ['name', 'call', 'bufp', 'buflenp']   # eWj''s cap parameters, in TWV's order (its argument list, read below)


def refuse(msg):
    print('mk_cares_whole_top: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def rd(p):
    return open(os.path.join(HERE, p), encoding='utf-8').read()


def run(args):
    p = subprocess.run([sys.executable, '-I'] + args, capture_output=True, text=True, cwd=HERE)
    if p.returncode != 0:
        sys.stderr.write(p.stderr)
        refuse('%s rc %d' % (args[0], p.returncode))
    return p.stdout.rstrip('\n')


def tok(name):
    return re.compile(r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'])" % re.escape(name))


def main(argv):
    outdir = HERE
    if argv[1:2] == ['--outdir']:
        outdir = argv[2]
    elif len(argv) > 1:
        refuse('usage: [--outdir DIR]')

    tl = rd(TL)
    hdr = re.search(r'Γ₀ = \[([^\]]*)\] \(index 0 first\)', tl)
    if not hdr:
        refuse('no CAP-VAR header in %s' % TL)
    gamma = [g.strip()[4:] for g in hdr.group(1).split(',')]
    print('Γ₀ (index 0 first, read from the header):', gamma)
    if sorted(gamma) != sorted(CAPS_ORDER):
        refuse('Γ₀ %s is not the four caps %s' % (gamma, CAPS_ORDER))

    ent = re.search(r'^def tl_cares_whole_mcvj ((?:\(ARG_\w+ : Int\) ?)+): Code :=\n  (\(.*\))\n', tl, re.M)
    if not ent:
        refuse('no entry def')
    params = re.findall(r'\(ARG_(\w+) : Int\)', ent.group(1))
    widths = re.findall(r'\(\.letOp \(\.m \(\.ofInt \.w(\d+)\)\) \[\(\.const \(\.int ARG_(\w+)\)\)\]', ent.group(2))
    print('entry parameters:', params, ' conversions (width, param):', widths)
    if [w[1] for w in widths] != params:
        refuse('the ofInt letOps do not convert the parameters in order')

    gj = rd(GJ)
    sw = re.search(r'^def sW \(n : Nat\) (.*) : Atom₂ :=$', gj, re.M)
    if not sw:
        refuse('no sW def')
    for w, p in widths:
        b = '(s_%s : BitVec %s)' % (p, w)
        if sw.group(1).count(b) != 1:
            refuse('sW has no binder %s' % b)
    print('sW binder types agree with the conversions: %d of %d' % (len(widths), len(params)))
    pre_lines = [l for l in gj.split('\n') if l.startswith('  Triple (RegionAt name Ln fn ∗')]
    if len(pre_lines) != 1:
        refuse('TWV\'s Triple line found %d times' % len(pre_lines))
    pm = re.match(r'  Triple (\(.*\)) \(\.app FatWj \(sW n ', pre_lines[0])
    if not pm:
        refuse('TWV\'s precondition not parsed')
    pre = pm.group(1)
    print('precondition (TWV\'s):', pre)
    twv = re.search(r'^def TWV \((\w+) (\w+) (\w+) (\w+) : Int\)', gj, re.M)
    if not twv or list(twv.groups()) != CAPS_ORDER:
        refuse('TWV\'s cap order is not %s' % CAPS_ORDER)

    s4 = rd(S4).split('\n')
    i = [k for k, l in enumerate(s4) if l.startswith('theorem queryW (')]
    if len(i) != 1:
        refuse('theorem queryW ( found %d times' % len(i))
    i = i[0]
    t = [k for k in range(i, i + 12) if s4[k] == '    TWV name call bufp buflenp Ln Lc fn']
    if len(t) != 1:
        refuse('queryW\'s TWV line found %d times in its first 12 lines' % len(t))
    t = t[0]
    L = s4[i:t + 6]
    if not (L[0].endswith('(gC gB gL : Int → Int)') and L[1].startswith('    (z : Int)') and s4[t - 1].endswith(') :')
            and L[-1].startswith('      0 s_dnsclass') and L[-1].endswith('gC gB gL := by')):
        refuse('queryW\'s statement is not in the expected shape')
    n_s = len(re.findall(r'\(s_\w+ : ', L[0]))
    print('queryW: statement lines %d-%d of %s (hypotheses %d-%d, TWV at %d); %d s_ binders'
          % (i + 1, t + 6, S4, i + 2, t, t + 1, n_s))
    hyps = '\n    '.join(l.strip() for l in s4[i + 1:t])[:-2]
    posts = [l.strip() for l in s4[t + 1:t + 5]]
    counts = {}
    for w, p in widths:
        r = tok('s_' + p)
        rep = '(BitVec.ofInt %s %s)' % (w, p)
        counts[p] = len(r.findall(hyps)) + sum(len(r.findall(x)) for x in posts)
        hyps = r.sub(rep, hyps)
        posts = [r.sub(rep, x) for x in posts]
    print('replacements per parameter (hypotheses + post values):', counts)
    left = re.findall(r"(?<![A-Za-z0-9_'.])s_\w+", hyps + ' '.join(posts))
    if left:
        refuse('s_ tokens remain: %s' % left)

    probe = rd(PROBE)
    inst = re.search(r'^theorem wf_wj : Tm\.wfB 4 \(eWj (\d+) (\d+) (\d+) (\d+) (\d+)\)', probe, re.M)
    if not inst:
        refuse('no wf_wj instance in the probe')
    d0, t0, i0, r0 = inst.groups()[:4]
    wit_at = [k for k, l in enumerate(s4) if l.startswith('example (call bufp buflenp : Int)')]
    if len(wit_at) != 2:
        refuse('%d witnesses in %s, expected 2' % (len(wit_at), S4))
    wits = []
    for k in wit_at:
        doc = s4[k - 1]
        call = s4[k + 1]
        cm = re.match(r'  queryW 0 call bufp buflenp (\d+) (\d+) (\(fun a => [^)]*\)) s_dnsclass s_type s_id s_rd (\d+)#32 ', call)
        if not cm or not doc.startswith('/--'):
            refuse('witness at line %d not in the expected shape' % (k + 1))
        proofs = s4[k + 2:k + 6]
        if not (proofs[0].startswith('    1 (by decide)') and proofs[3] == '    (by decide)'):
            refuse('witness proofs at line %d not in the expected shape' % (k + 3))
        wits.append((doc, cm.group(1), cm.group(2), cm.group(3), cm.group(4), proofs))
    print('witnesses: instance (dnsclass, type, id, rd) =', (d0, t0, i0, r0), '; max_udp_size, Ln, Lc =',
          [(w[4], w[1], w[2]) for w in wits])

    closed = run(['tools/splice_entry_cv.py', TL, 'tl_cares_whole_mcvj', 'FatWj'] + ['%s=%s' % (p, p) for p in params]
                 + ['--'] + ['%s=%s' % (c, c) for c in gamma])
    opened = run(['tools/splice_entry.py', TL, 'tl_cares_whole_mcvj', 'FatWj'] + ['%s=%s' % (p, p) for p in params])

    P = ' '.join(params)
    C = ' '.join(CAPS_ORDER)
    subst = '(eWj %s)' % P
    for c in gamma:
        subst = '(%s.subst 0 (.const (.cap %s) : Atom₂))' % (subst, c)
    head = '''/-
  STATUS-vir row 801 stage T (PREDICTIONS-CARES-WHOLE-X86-TOP; GENERATED by tools/mk_cares_whole_top.py, do not edit): the TOP
  BRIDGE of the whole of c-ares ares_create_query 1.12.0 over its hardened term (TL_cares_whole_mcvj.lean). `eWj'` is the
  CLOSED instance (Γ₀ = [%s], index 0 first, each substituted in turn); `eWj'_eq` folds it to the
  entry by the stepper's own normaliser over `eWj_eq` and FatWj_subst, so the dispatcher's body is never traversed; `query_wj`
  steps the five `ofInt` conversions and lands on row 792's queryW at tag 0. Its hypotheses and post values are queryW's text
  with each converted parameter in place of its slot. Two closed witnesses at the probe's instance.
-/
import Brownfield.GreenCaresWholeJS4c2

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR)
''' % ', '.join('CAP_' + c for c in gamma)
    thm = '''/-- **The whole of c-ares ares_create_query 1.12.0 FROM ITS TOP** (the W twin's hardened term, T's term for it, closed by its
  four caps). From name's first zero at z and the C's own heap region, the program's entry, its parameters converted as T
  converts them (`ofInt`), satisfies queryW's value triple (Triple: no run faults, and every return reached returns query's
  code with the four regions as PostW states). Each `BitVec.ofInt N x` below stands where queryW has the slot `s_x`. -/
theorem query_wj (%s %s : Int) (Ln Lc : Nat) (fn gC gB gL : Int → Int)
    %s :
    Triple %s
      (eWj' %s %s)
      (PostW name call bufp buflenp Ln Lc fn
        %s
        %s
        %s
        %s) := by
  rw [eWj'_eq]
  vrunVJ FatWj_subst
  exact jWj (queryW name call bufp buflenp Ln Lc fn %s gC gB gL z hz hzL hz31 hz0 hnz hbyte hLc) rfl rfl
''' % (P, C, hyps, pre, P, C, posts[0], posts[1], posts[2], posts[3], ' '.join(['_'] * n_s))
    green = head + '''
/-- The CLOSED instance of the whole's cap-var term: Γ₀ = [%s] (index 0 first), each substituted in turn. -/
def eWj' (%s %s : Int) : Tm₂ :=
  %s

/-- The OPEN entry with the dispatcher's fix atom as `FatWj` (the right-hand side is tools/splice_entry.py's output, spliced by
  tools/mk_cares_whole_top.py, never typed). -/
theorem eWj_eq (%s : Int) : eWj %s =
    %s := rfl

/-- The closed instance folds to the entry with the caps in the state's four cap slots (the right-hand side is
  tools/splice_entry_cv.py's output, spliced by tools/mk_cares_whole_top.py, never typed). Proved through `eWj_eq` by the
  stepper's normaliser: `FatWj_subst` replaces the four substitutions into the dispatcher, whose body is never evaluated. -/
theorem eWj'_eq (%s %s : Int) : eWj' %s %s =
    %s := by
  unfold eWj'; rw [eWj_eq]; vnorm FatWj_subst

%s''' % (', '.join('CAP_' + c for c in gamma), P, C, subst[1:-1], P, P, opened, P, C, P, C, closed, thm)
    green += '\n/-! ### Witnesses: the hypotheses hold of a concrete name ("a", its NUL at 1) and the C\'s own region, at the probe\'s instance -/\n'
    for doc, Ln, Lc, fn, mus, proofs in wits:
        green += '\n%s\nexample (call bufp buflenp : Int) (gC gB gL : Int → Int) :=\n  query_wj %s %s %s %s %s 0 call bufp buflenp %s %s %s gC gB gL\n%s\n' % (
            doc, d0, t0, i0, r0, mus, Ln, Lc, fn, '\n'.join(proofs))
    green += '''
end Brownfield.WJ

#print axioms Brownfield.WJ.eWj_eq
#print axioms Brownfield.WJ.eWj'_eq
#print axioms Brownfield.WJ.query_wj
'''
    old_i = "(eWj' %s %s)" % (P, C)
    new_i = "(eWj' %s name call buflenp bufp)" % P
    if thm.count(old_i) != 1 or thm.count('theorem query_wj ') != 1:
        refuse('the red\'s edit is not unique')
    red_thm = thm.replace(old_i, new_i).replace('theorem query_wj ', 'theorem query_wj_capswap ')
    red = '''/-
  STATUS-vir row 801 stage T (PREDICTIONS-CARES-WHOLE-X86-TOP): the RED, GENERATED by tools/mk_cares_whole_top.py from
  query_wj's text whole, ONE change: the instance's bufp and buflenp SWAPPED, so the program writes *buflenp's value into bufp's
  cell and *bufp's into buflenp's, while the post keeps queryW's. Expected: ONE error, on the `exact` line.
-/
import Brownfield.GreenCaresWholeJTop

namespace Brownfield.WJ.RT
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR)

%s
end Brownfield.WJ.RT
''' % red_thm
    gp = os.path.join(outdir, 'Brownfield/GreenCaresWholeJTop.lean')
    rp = os.path.join(outdir, 'attempts/GreenCaresWholeJTopRed.lean')
    os.makedirs(os.path.dirname(gp), exist_ok=True)
    os.makedirs(os.path.dirname(rp), exist_ok=True)
    open(gp, 'x', encoding='utf-8').write(green)
    open(rp, 'x', encoding='utf-8').write(red)
    for path, text, needle in ((gp, green, 'exact jWj (queryW '), (rp, red, 'exact jWj (queryW ')):
        ls = [k + 1 for k, l in enumerate(text.split('\n')) if l.strip().startswith(needle)]
        print('%s: %d lines; the exact line(s): %s' % (os.path.relpath(path, outdir), text.count('\n'), ls))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
