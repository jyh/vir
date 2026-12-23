#!/usr/bin/env python3
"""mk_needs_domain_j.py — STATUS-vir row 760 (PREDICTIONS-HARDENED-NJ-1): the HARDENED `p1_value_needs_domain`. Row 756's
`unesc_item5_j` carries row 704's no-bug clause; this shows the clause is still NECESSARY over the hardened cap-var instance
`eUpj'`: without it the hardened p1 value statement is false, refuted on V2 (`\\` NUL `x` NUL `AAAA` NUL) whose cells are all bytes.

usage: python3 -I tools/mk_needs_domain_j.py [--dry-run OUT]   (run from brownfield/; writes Brownfield/NeedsDomainJ.lean, 'x')

Each output declaration is a SOURCE declaration under replacements, each asserted to apply exactly as often as listed, every one
printed (nothing is retyped whole):
  * `refute_of_stuck_e` (generic, any Tm₂ `e` and precondition `P`) = RefuteUnesc's `refute_of_stuck` with T's code family `t`
    and its lift equation `hlift` removed: the S1 run is of `lowerT e` itself (RefuteCrc32Cv's route for a cap-var term);
  * `frag_upj`, `p1V2cvj`, `p1_refuted_V2cvj` = RefuteJ's `frag_ppj`, `p1V2j`, `p1_refuted_V2j` with the `_mcj` term replaced by
    the cap-var instance (`lowerT (eUpj' …)` in the run, `eUpj' …` in the triple), at the plain fuel 500 (the probe bf-657: first
    stuck at 357, stuck at 500); `frag_upj` takes RefuteCrc32Cv's `maxRecDepth` (frag_cv, the cap-var precedent);
  * `P1ValueNoBugClauseJ`, `p1_value_needs_domain_j` = GreenUnescD6P1V's `P1ValueNoBugClause`, `p1_value_needs_domain` under
    tools/mk_item5_j.py's DERIVED term map (eUnescPackedP1 -> eUpj'), the hbyte premise (unesc_packed_p1_cvj_value's binder text)
    inserted as the LAST premise, and its argument at V2 from mk_item5_j's checked template (`hbyte_arg`, 9 cells read from
    bV2's `def`).
Checks (refuse, rc 1): every replacement count; no `_mcj`/`tl_unesc_packed` name, `hlift` or `t Lf size 0` survives; the
term map's pair for eUnescPackedP1 is eUpj' (from the alignment, not typed).
LIMITS: text, not elaboration; whether the output builds is the build's question."""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mk_item5_j as I  # noqa: E402

B = 'Brownfield'
OUT = os.path.join(B, 'NeedsDomainJ.lean')


def die(msg):
    raise SystemExit('mk_needs_domain_j: REFUSED, ' + msg)


def block(text, head):
    """The declaration starting at the line that begins with HEAD, through the line before the next blank line; with the
    docstring and `set_option … in` lines directly above it."""
    lines = text.split('\n')
    i = [k for k, l in enumerate(lines) if l.startswith(head)]
    if len(i) != 1:
        die('%r on %d lines' % (head, len(i)))
    a = i[0]
    while a > 0 and (lines[a - 1].startswith('set_option ') or lines[a - 1].startswith('/--') or
                     (lines[a - 1].startswith('  ') and any(lines[b].startswith('/--') for b in range(max(0, a - 6), a)))):
        a -= 1
    k = i[0] + 1
    while k < len(lines) and lines[k].strip():
        k += 1
    return '\n'.join(lines[a:k])


def rep(s, pairs, what):
    for old, new, n in pairs:
        c = s.count(old)
        if c != n:
            die('%s: %r occurs %d times, expected %d' % (what, old, c, n))
        s = s.replace(old, new)
        print('   %s: %r -> %r (x%d)' % (what, old[:60], new[:60], n))
    return s


def opens_after_ns(text, ns):
    lines = text.split('\n')
    k = lines.index('namespace %s' % ns) + 1
    out = []
    while k < len(lines) and (lines[k].startswith('open ') or lines[k].startswith('  ') and out):
        if lines[k].startswith('open '):
            out.append(lines[k])
        else:
            out[-1] += '\n' + lines[k]
        k += 1
    return out


def main(argv):
    dry = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    m, binder_of, _ = I.term_map()
    if m.get('eUnescPackedP1') != "eUpj'":
        die('the derived term map sends eUnescPackedP1 to %r' % m.get('eUnescPackedP1'))
    hb = binder_of['unesc_packed_p1_cvj_value']
    premise = '(' + hb[len('(hbyte : '):-1] + ')'   # parenthesised: a bare `∀ j, … →` would scope over the Triple (dry run 1)

    ru = I.read('RefuteUnesc')
    ros = block(ru, 'theorem refute_of_stuck ')
    ros = rep(ros, [
        ('theorem refute_of_stuck (t : Int → Int → Int → Code) (Lf Lu : Nat) (size : Int) (ff fu : Int → Int) (σ : Store)',
         '/-- Row 760: refute_of_stuck for ANY term `e` and precondition `P`; the S1 run is of `lowerT e` itself. -/\n'
         'theorem refute_of_stuck_e (e : Tm₂) (P : Assn) (σ : Store)', 1),
        ('(hok : Fragment.ok (raiseT (t Lf size 0)) = true) (hlift : lowerT (raiseT (t Lf size 0)) = t Lf size 0)',
         '(hok : Fragment.ok e = true)', 1),
        ('(hpre : (RegionAt 0 Lf ff ∗ RegionAt Lf Lu fu) σ)', '(hpre : P σ)', 1),
        ('(.run (t Lf size 0) [] [], σ)', '(.run (lowerT e) [] [], σ)', 2),
        ('¬ Triple (RegionAt 0 Lf ff ∗ RegionAt Lf Lu fu) (raiseT (t Lf size 0)) Q', '¬ Triple P e Q', 1),
        ('s1_nostick (raiseT (t Lf size 0)) hok', 's1_nostick e hok', 1),
        ('rw [hlift, store_empty_union_right] at hns', 'rw [store_empty_union_right] at hns', 1),
    ], 'refute_of_stuck_e')
    for bad in ('t Lf size 0', 'hlift', 'Lf', 'raiseT'):
        if bad in ros:
            die('refute_of_stuck_e keeps %r' % bad)

    rj = I.read('RefuteJ')
    frag = rep(block(rj, 'theorem frag_ppj '), [
        ('theorem frag_ppj (a b c d : Int) : Fragment.ok (raiseT (tl_unesc_packed_mcj a b c d)) = true := rfl',
         'set_option maxRecDepth 200000 in\ntheorem frag_upj (a b c d : Int) : Fragment.ok (eUpj\' a b c d) = true := rfl', 1)],
        'frag_upj')
    stuck = rep(block(rj, 'theorem p1V2j '), [
        ('theorem p1V2j ', 'theorem p1V2cvj ', 1),
        ('(.run (tl_unesc_packed_mcj bV2.length LuV2 0 kV2) [] []', '(.run (lowerT (eUpj\' bV2.length LuV2 0 kV2)) [] []', 1),
        ('/-- DR1: p1 on V2', '/-- Row 760 (DR1 over the HARDENED cap-var instance, probe bf-657: first stuck at 357): p1 on V2', 1),
    ], 'p1V2cvj')
    refd = rep(block(rj, 'theorem p1_refuted_V2j '), [
        ('theorem p1_refuted_V2j ', 'theorem p1_refuted_V2cvj ', 1),
        ('(raiseT (tl_unesc_packed_mcj bV2.length LuV2 0 kV2)) Q', '(eUpj\' bV2.length LuV2 0 kV2) Q', 1),
        ('refute_of_stuck (fun a b c => tl_unesc_packed_mcj a b c kV2) bV2.length LuV2 LuV2 (byteF bV2) (fun _ => 0) (wst bV2 LuV2)\n'
         '    (frag_ppj _ _ _ _) (lift_ppj _ _ _ _) preV2.1 preV2.2 500 (Bool.and_eq_true _ _ ▸ p1V2j).1 Q',
         'refute_of_stuck_e _ _ (wst bV2 LuV2) (frag_upj _ _ _ _) preV2.1 preV2.2 500 (Bool.and_eq_true _ _ ▸ p1V2cvj).1 Q', 1),
    ], 'p1_refuted_V2cvj')
    for d in (frag, stuck, refd):
        if '_mcj' in d or 'tl_unesc_packed' in d:
            die('a hardened refutation keeps the _mcj term')

    gp = I.read('GreenUnescD6P1V')
    clause = block(gp, 'def P1ValueNoBugClause ')
    clause = rep(I.map_text(clause, {'eUnescPackedP1': m['eUnescPackedP1']}), [
        ('/-- IL1\'s statement WITHOUT the domain\'s first clause (no argument hits the bug). -/',
         '/-- Row 760: row 756\'s hardened p1 value statement (`unesc_packed_p1_cvj_value`) WITHOUT the no-bug clause. -/', 1),
        ('def P1ValueNoBugClause ', 'def P1ValueNoBugClauseJ ', 1),
        ('(joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat →\n',
         '(joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat →\n    %s →\n' % premise, 1),
    ], 'P1ValueNoBugClauseJ')
    nd = block(gp, 'theorem p1_value_needs_domain ')
    head = 'Brownfield.SRD.p1_refuted_V2 _ (h '
    if nd.count(head) != 1:
        die('the plain needs-domain proof is not one application of p1_refuted_V2')
    s0 = nd.index(head) + len(head) - 1
    args, end = I.args_of(nd, s0, 14)
    if len(args) != 14 or nd[end:].strip() != ')':
        die('the plain proof passes %d arguments to h, %r after' % (len(args), nd[end:][:20]))
    nd = nd[:end] + '\n    ' + I.hbyte_arg('Brownfield.SRD.bV2', I.list_len(I.index(), 'bV2')).replace('\n', '\n    ') + nd[end:]
    nd = rep(nd, [
        ('theorem p1_value_needs_domain : ¬ P1ValueNoBugClause', 'theorem p1_value_needs_domain_j : ¬ P1ValueNoBugClauseJ', 1),
        ('Brownfield.SRD.p1_refuted_V2 _', 'p1_refuted_V2cvj _', 1),
    ], 'p1_value_needs_domain_j')
    nd = nd.replace(nd[:nd.index('theorem p1_value_needs_domain_j')],
                    '/-- Row 760: the hardened statement is FALSE without the no-bug clause: V2 (every cell a byte, so `hbyte` holds)\n'
                    '  meets every other hypothesis, and the hardened p1 sticks on it (`p1_refuted_V2cvj`). -/\n', 1)

    out = ['/-',
           '  STATUS-vir row 760 (PREDICTIONS-HARDENED-NJ-1): the HARDENED `p1_value_needs_domain`. Row 756\'s `unesc_item5_j` carries',
           '  row 704\'s no-bug clause; over the hardened cap-var instance `eUpj\'` that clause is still NECESSARY: the hardened p1',
           '  sticks on V2 (`\\` NUL `x` NUL `AAAA` NUL), whose cells are all bytes, at the plain refutation\'s own probe. GENERATED by',
           '  tools/mk_needs_domain_j.py from RefuteUnesc (`refute_of_stuck`), RefuteJ (`frag_ppj`, `p1V2j`, `p1_refuted_V2j`) and',
           '  GreenUnescD6P1V (`P1ValueNoBugClause`, `p1_value_needs_domain`) under printed replacements; no source file is edited.',
           '-/',
           'import Brownfield.GreenUnescD6P1CvJV',
           'import Brownfield.RefuteJ',
           '',
           'namespace Brownfield.NDJ',
           '',
           'section',
           '-- RefuteUnesc\'s opens; its namespace Brownfield.SR whole']
    out += opens_after_ns(ru, 'Brownfield.SR') + ['open Brownfield.SR', '', ros, '', 'end', '',
                                                  'section', '-- RefuteJ\'s SRD opens; Brownfield.SRD whole']
    out += opens_after_ns(rj, 'Brownfield.SRD') + ['open Brownfield.SRD', 'open Brownfield.UPJ (eUpj\')', '',
                                                   frag, '', stuck, '', refd, '', 'end', '',
                                                   'section', '-- GreenUnescD6P1V\'s opens; Brownfield.SP1 whole']
    out += opens_after_ns(gp, 'Brownfield.SP1') + ['open Brownfield.SP1', 'open Brownfield.UPJ (eUpj\')', '', clause, '', nd, '',
                                                   'end', '', 'end Brownfield.NDJ', '']
    out += ['#print axioms Brownfield.NDJ.%s' % n for n in ('refute_of_stuck_e', 'p1V2cvj', 'p1_refuted_V2cvj',
                                                             'p1_value_needs_domain_j')]
    body = '\n'.join(out) + '\n'
    if dry:
        open(dry, 'w', encoding='utf-8').write(body)
        print('mk_needs_domain_j: DRY %s (%d lines)' % (dry, body.count('\n')))
    else:
        with open(OUT, 'x', encoding='utf-8') as f:
            f.write(body)
        print('mk_needs_domain_j: wrote %s (%d lines)' % (OUT, body.count('\n')))


if __name__ == '__main__':
    main(sys.argv[1:])
