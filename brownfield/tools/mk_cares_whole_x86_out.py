#!/usr/bin/env python3
"""mk_cares_whole_x86_out.py — STATUS-vir row 801 stage X2 (PLAN-CARES-WHOLE-X86-G §1): the whole of c-ares's OUTPUT at x86, row
804's construction (tools/mk_x86_out_writer.py) re-aimed at THREE regions. From S2B/X86Wj.lean's `cares_whole_x86j_value` (X1,
binders unchanged) it writes `cares_whole_x86j_out`: G_mem in place of G; the Transfer's value AND store halves; and in the done
branch, for the heap (every i < Lc) and the two cells (i < 1), the CPU's 8-byte word at the region's cell i is the region's
contents as the value triple's post states them.

usage: python3 -I tools/mk_cares_whole_x86_out.py [--outdir DIR] [--probe]
       writes DIR/Brownfield/S2B/X86OutWj.lean and DIR/attempts/X86OutWjRed.lean (opened 'x'); with --probe,
       DIR/attempts/X86OutWjProbe.lean only (namespace .P; not of record).

CAPTURED, never typed: the three regions' contents functions, from `wj_value_typed`'s store half (S2B/TransferWj.lean,
`RegionAt <cap> <len> (<f>)`), and the region order of that assertion. Each region is brought RIGHTMOST by a fixed composition of
VIRL2's `sep_assoc'`, `sep_swap`, `sep_comm` (∗ is infixr), chosen by its position, then read by S3.B.G's `regionAt_right_cell` and
`readback_cell` (row 803's lemmas). Every edit of the X1 text is asserted to occur once.
The red: the heap read-back claims the OLD contents `gC (call + i)`.
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)


def refuse(msg):
    print('mk_cares_whole_x86_out: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def balanced(t, s):
    """t[s] == '('; the index just past its matching ')'."""
    d = 0
    for p in range(s, len(t)):
        if t[p] == '(':
            d += 1
        elif t[p] == ')':
            d -= 1
            if d == 0:
                return p + 1
    refuse('unbalanced at %d' % s)


def main(argv):
    outdir, probe = HERE, '--probe' in argv
    a = [x for x in argv[1:] if x != '--probe']
    if a[:1] == ['--outdir'] and len(a) == 2:
        outdir = a[1]
    elif a:
        refuse('usage: [--outdir DIR] [--probe]')
    tw = open(os.path.join(HERE, 'Brownfield/S2B/TransferWj.lean'), encoding='utf-8').read()
    i0 = tw.index('theorem wj_value_typed ')
    k = tw.index('∃ σq, Store.Disj σq σf ∧ σ\' = σq ⊎ σf ∧', i0)
    seg = tw[k:tw.index(':= by', k)]
    regs = []
    for m in re.finditer(r'RegionAt (\w+) (\w+) ', seg):
        st = m.end()
        if seg[st] == '(':
            e = balanced(seg, st)
            regs.append((m.group(1), m.group(2), seg[st:e]))
        else:
            regs.append((m.group(1), m.group(2), re.match(r'\w+', seg[st:]).group(0)))
    if [r[0] for r in regs] != ['name', 'call', 'bufp', 'buflenp']:
        refuse('the post\'s regions are %s' % [r[0] for r in regs])
    # each region brought rightmost (A ∗ (B ∗ (C ∗ D)), infixr)
    wjo = ''.join(l + '\n' for l in tw.split('\n') if l.startswith('open Brownfield.WJ ('))   # card port-derive-opens: read, not typed
    if not wjo:
        refuse('TransferWj opens no Brownfield.WJ names')
    move = {1: 'sep_comm (sep_swap hQ)', 2: 'sep_assoc\' (sep_comm (sep_assoc\' (sep_assoc\' hQ)))',
            3: 'sep_assoc\' (sep_assoc\' hQ)'}
    x1 = open(os.path.join(HERE, 'Brownfield/S2B/X86Wj.lean'), encoding='utf-8').read()
    a0 = x1.index('/-- **cares_whole_x86j_value.**')
    b0 = x1.index('\nend Brownfield.S2BX', a0)
    t = x1[a0:b0 + 1]

    def edit(old, new):
        nonlocal t
        if t.count(old) != 1:
            refuse('anchor occurs %d times: %r' % (t.count(old), old[:70]))
        t = t.replace(old, new)
    edit('/-- **cares_whole_x86j_value.**', '/-- **cares_whole_x86j_out.** (cares_whole_x86j_value, carried, through G_mem) WITH THE OUTPUT: in the '
         'done branch the CPU\'s 8-byte words at the heap\'s cells i < Lc (the query bytes), at *bufp and at *buflenp are the '
         'contents the value triple\'s post states.')
    edit('theorem cares_whole_x86j_value ', 'theorem cares_whole_x86j_out ')
    vr = re.search(r'          VIRC\.B\.VRel (.*?) ws\) ∨\n', t, re.S)
    if not vr:
        refuse('the VRel conjunct was not found')
    rb = ''
    for idx, (cap, ln, f) in enumerate(regs[1:], start=1):
        # each read-back PARENTHESISED: a ∀ body extends to the right, so an unparenthesised second conjunct would sit inside the
        # first ∀ (bf-835; the writer's single read-back was last, so its form never showed it)
        rb += (' ∧\n          (∀ i : Nat, i < %s → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) 8 =\n'
               '            BitVec.ofInt 64 (%s (%s + (i : Int))))' % (ln, cap, f, cap))
    edit(vr.group(0), vr.group(0)[:-len(') ∨\n')] + rb + ') ∨\n')
    edit('S3.B.G.compile_x86_noovf', 'S3.B.G.compile_x86_mem')
    rw = re.search(r'  rw \[\((wj_value_typed [^()]*)\)\.1\] at h\n  exact ⟨mm, h⟩\n', t)
    if not rw:
        refuse('the value rewrite was not found')
    proof = ('  obtain ⟨hval, σq, -, hσ\', hQ⟩ :=\n    %s\n  rw [hval] at h\n'
             '  rcases h with ⟨ws, m\', hR, hv, -, hm\', hRR⟩ | hres\n'
             '  · refine ⟨mm, .inl ⟨ws, m\', hR, hv, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩\n' % rw.group(1))
    for idx in (1, 2, 3):
        proof += ('    · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) (%s) hi\n'
                  '      rw [← hσ\'] at hRq hHq\n'
                  '      exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hi hHq\n' % move[idx])
    proof += '  · exact ⟨mm, .inr hres⟩\n'
    edit(rw.group(0), proof)
    ns = 'Brownfield.S2BX' + ('.P' if probe else '')
    head = ('/-\n  STATUS-vir row 801 stage X2 (PLAN-CARES-WHOLE-X86-G; GENERATED by tools/mk_cares_whole_x86_out.py from S2B/X86Wj.lean\'s\n'
            '  cares_whole_x86j_value, binders unchanged; do not edit): the whole of c-ares ares_create_query 1.12.0 at x86 WITH ITS\n'
            '  OUTPUT, through G_mem: the heap\'s query bytes, *bufp and *buflenp read back (row 803/804\'s lemmas, three regions).\n-/\n'
            'import Brownfield.S2B.X86Wj\nimport Brownfield.S2B.ReadBackT\n\nnamespace %s\n'
            'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB%s\n'
            'open Brownfield.SL (NoZ)\nopen Brownfield.SU (bsR put)\n' % (ns, ' Brownfield.S2BX' if probe else '') + wjo + '\n')
    green = head + t + '\nend %s\n' % ns
    files = []
    if probe:
        files.append(('attempts/X86OutWjProbe.lean', green))
    else:
        green += '\n#print axioms Brownfield.S2BX.cares_whole_x86j_out\n'
        files.append(('Brownfield/S2B/X86OutWj.lean', green))
        f1 = regs[1][2]
        old = 'BitVec.ofInt 64 (%s (call + (i : Int)))' % f1
        if t.count(old) != 1:
            refuse('the red\'s anchor is not unique')
        tr = t.replace(old, 'BitVec.ofInt 64 (gC (call + (i : Int)))').replace('theorem cares_whole_x86j_out ',
                                                                               'theorem cares_whole_x86j_out_old ')
        red = ('/-\n  STATUS-vir row 801 stage X2 (PREDICTIONS-CARES-WHOLE-X86-X2): the RED, GENERATED by tools/mk_cares_whole_x86_out.py:\n'
               '  cares_whole_x86j_out\'s text whole, ONE change: the heap read-back claims the OLD contents gC (call + i).\n-/\n'
               'import Brownfield.S2B.X86OutWj\n\nnamespace Brownfield.S2BX.RO\n'
               'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX\n'
               'open Brownfield.SL (NoZ)\nopen Brownfield.SU (bsR put)\n' + wjo + '\n' + tr + '\nend Brownfield.SRCWJ.RO\n')
        red = red.replace('\nend Brownfield.SRCWJ.RO\n', '\nend Brownfield.S2BX.RO\n')
        files.append(('attempts/X86OutWjRed.lean', red))
    for rel, text in files:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        extra = ''
        if rel.endswith('Red.lean'):
            ls = text.split('\n')
            extra = '; the old-contents claim on line(s) %s' % [j + 1 for j, l in enumerate(ls) if 'gC (call + (i : Int))' in l]
        print('%s: %d lines%s' % (rel, text.count('\n'), extra))
    print('regions read back: %s' % ', '.join('%s (%s cells)' % (c, l) for c, l, _ in regs[1:]))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
