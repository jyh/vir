#!/usr/bin/env python3
"""mk_cares_whole_s3d.py — STATUS-vir row 801 stage S3d (PREDICTIONS-CARES-WHOLE-X86-S3D): stage 3's COMPOSITION for the whole of
c-ares ares_create_query, from the program's TOP, and its transfer onto the TYPED instance S2B compiles.

usage: python3 -I tools/mk_cares_whole_s3d.py [--outdir DIR] [--probe]
       writes DIR/Brownfield/S2B/SrcWj5.lean and DIR/attempts/SrcWj5Red.lean (opened 'x'); with --probe, DIR/attempts/SrcWj5Probe.lean
       only (the same text in an attempts namespace; not of record).

- `wj_block0`: block 0 in range on every store with region map R (name's region of length Ln ≤ 2^60), from ANY state: S3c-1's
  `w0F`, its block-15 hypothesis supplied by S3b's `w15R` at q = name.addr = p = 0 (the frame read from SrcWj1's SRWl), whose
  block-46 hypothesis is S3c-2b's `w46F`.
- `cares_whole_srcInRange` (SrcFj's `cares_fixed_cvj_srcInRange` form): the closed instance `eWj'` is in range on every store whose
  name region has length Ln ≤ 2^60: `eWj'_eq` (stage T), the entry's five `ofInt` letOps stepped by `vrunRSNJ`, then the jump into
  the dispatcher at block 0, its state unified by `rfl` (never typed).
- `wj_srcInRange_typed` (SrcTypedFj's form): the typed instance, by the generic `srcInRange_transfer` and S12's three facts
  (`wj_frag_eWj'`, `wj_frag_typed`, `wj_lowerT_link`). No ⟶₂ lemma about the whole is added.
The red: `cares_whole_srcInRange`'s text whole, ONE change: the jump's state named with dnsclass + 1 in its first slot.
READ, never typed: SRW's binders (S2B/SrcWj0.lean) and SRWl's frame order (S2B/SrcWj1.lean).
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)


def refuse(msg):
    print('mk_cares_whole_s3d: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def main(argv):
    outdir, probe = HERE, '--probe' in argv
    a = [x for x in argv[1:] if x != '--probe']
    if a[:1] == ['--outdir'] and len(a) == 2:
        outdir = a[1]
    elif a:
        refuse('usage: [--outdir DIR] [--probe]')
    sk = open(os.path.join(HERE, 'Brownfield/S2B/SrcWj0.lean'), encoding='utf-8').read()
    sd = re.search(r'^def SRW \(R : Finmap \(fun _ : Int => Nat\)\) \(name call bufp buflenp : Int\) \(k : Nat\) (.*) : Prop :=$',
                   sk, re.M)
    if not sd:
        refuse('no SRW def')
    binders = re.findall(r'\((s_\w+) : ([^)]*)\)', sd.group(1))
    names = [b for b, _ in binders]
    w1 = open(os.path.join(HERE, 'Brownfield/S2B/SrcWj1.lean'), encoding='utf-8').read()
    m = re.search(r'^def SRWl \(R : Finmap \(fun _ : Int => Nat\)\) \(name call bufp buflenp : Int\) (.*)$', w1, re.M)
    frame = re.findall(r'\((f_\w+) : [^)]*\)', m.group(1)) if m else []
    if len(frame) != 13:
        refuse('SRWl\'s frame has %d binders' % len(frame))
    # the state block 15 is reached in: T's initial values (S3c-1's w0F), len l and w6 w
    at15 = {'s_retval': '0#32', 's_dnsclass_addr': 's_dnsclass', 's_type_addr': 's_type', 's_id_addr': 's_id',
            's_rd_addr': 's_rd', 's_max_udp_size_addr': 's_max_udp_size', 's_len': 'l', 's_buflen': '0#64', 's_w6': 'w',
            's_w6137': '0#64', 's_q': '0', 's_name_addr': '0', 's_p': '0'}
    fr = ' '.join(at15.get('s_' + f[2:], 's_' + f[2:]) for f in frame)
    at46 = dict(at15, s_len='ln', s_q='t', s_name_addr='m', s_p='p', s_48='b15', s_65='b31')

    def args(sub=None):
        sub = sub or {}
        return ' '.join(sub.get(n, n) for n in names)
    B = ' '.join('(%s : %s)' % b for b in binders)
    R = 'R name call bufp buflenp'
    FR = R + ' Ln hf hLn'
    U = args()
    blk0 = '''
/-- **Block 0 in range from ANY state (row 801 S3d)**: S3c-1's front `w0F`, its block-15 hypothesis S3b's `w15R` at q = name.addr =
  p = 0 (the frame: T's initial values, len l, w6 w), whose block-46 hypothesis is S3c-2b's `w46F`. -/
theorem wj_block0 %(B)s :
    SRW %(R)s 0 %(U)s := by
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine w0F %(FR)s %(U)s (fun l w => ?_)
  exact w15R %(R)s %(FR13)s Ln hf hLn 0#32 l 0 0 0 s_48 s_65 (le_refl _) (le_refl _) (le_refl _) (by omega)
    (fun ln t m p b15 b31 h0 hq => w46F %(FR)s %(A46)s h0 hq)
''' % dict(B=B, R=R, U=U, FR=FR, FR13=fr, A46=args(at46))
    us = ' '.join(['_'] * 20)

    def top(nm, first='_'):
        return '''
/-- **The whole of c-ares ares_create_query 1.12.0 in range FROM ITS TOP (row 801 S3d)**: the closed instance `eWj'` evaluates
  in-range atoms at every configuration of its ⟶₂ run, on every store whose name region has length Ln ≤ 2^60. Nothing else is
  assumed: no cell value, no heap region, no room. -/
theorem %s (dnsclass type id rd max_udp_size name call bufp buflenp : Int) (Ln : Nat) (σ : Store)
    (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
    SrcInRange (WJ.eWj' dnsclass type id rd max_udp_size name call bufp buflenp, σ) := by
  rw [WJ.eWj'_eq]
  vrunRSNJ WJ.FatWj_subst
  exact jRWn (wj_block0 σ.R name call bufp buflenp Ln hf hLn %s %s σ rfl) rfl rfl
''' % (nm, first, ' '.join(['_'] * 19))
    typed = '''
namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2

/-- **The typed instance S2B compiles, in range (row 801 S3d)**: stage 3's fact about `eWj'` carried across the annotations by
  the generic `srcInRange_transfer` and S12's one-`lowerT` link (SrcTypedFj's form). -/
theorem wj_srcInRange_typed (dnsclass type id rd max_udp_size name call bufp buflenp : Int) (Ln : Nat) (σ : Store)
    (hf : σ.R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60) :
    SrcInRange (instL 0 [.const (.cap call), .const (.cap buflenp), .const (.cap bufp), .const (.cap name)]
      (eTyWj dnsclass type id rd max_udp_size), σ) :=
  ST.srcInRange_transfer σ (wj_frag_eWj' dnsclass type id rd max_udp_size name call bufp buflenp)
    (wj_frag_typed dnsclass type id rd max_udp_size name call bufp buflenp)
    (wj_lowerT_link dnsclass type id rd max_udp_size name call bufp buflenp).symm
    (SRCWJ.cares_whole_srcInRange dnsclass type id rd max_udp_size name call bufp buflenp Ln σ hf hLn)

end Brownfield.S2BS
'''
    hdr = ('/-\n  STATUS-vir row 801 stage S3d (PREDICTIONS-CARES-WHOLE-X86-S3D; GENERATED by tools/mk_cares_whole_s3d.py, do not edit):\n'
           '  stage 3 for the whole of c-ares ares_create_query 1.12.0 FROM ITS TOP. `wj_block0` composes S3c-1\'s w0F, S3b\'s w15R and\n'
           '  S3c-2b\'s w46F (block 0 from any state); `cares_whole_srcInRange` steps the entry\'s five `ofInt` letOps and jumps into it;\n'
           '  `wj_srcInRange_typed` carries it onto the typed instance by `srcInRange_transfer` and S12\'s three facts.\n-/\n')
    imports = ('import Brownfield.S2B.SrcWj4\nimport Brownfield.GreenCaresWholeJTop\nimport Brownfield.S2B.SrcTransfer\n'
               'import Brownfield.S2B.TransferWj\n')
    ns = 'Brownfield.SRCWJ' if not probe else 'Brownfield.SRCWJ.P5'
    pre = '\nnamespace %s\nopen VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN%s\n' % (
        ns, ' Brownfield.SRCWJ' if probe else '')
    sec = ('\nsection\nvariable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) (Ln : Nat) '
           '(hf : R.lookup name = some Ln)\n    (hLn : Ln ≤ 2 ^ 60)\ninclude hf hLn\n')
    if probe:
        text = (hdr + imports + pre + sec + blk0 + '\nend\n' + top('cares_whole_srcInRange') + '\nend %s\n' % ns
                + typed.replace('SRCWJ.cares_whole_srcInRange', 'SRCWJ.P5.cares_whole_srcInRange')
                .replace('namespace Brownfield.S2BS', 'namespace Brownfield.S2BS.P5').replace('end Brownfield.S2BS',
                                                                                         'end Brownfield.S2BS.P5'))
        files = [('attempts/SrcWj5Probe.lean', text)]
    else:
        green = (hdr + imports + pre + sec + blk0 + '\nend\n' + top('cares_whole_srcInRange') + '\nend Brownfield.SRCWJ\n' + typed
                 + ''.join('\n#print axioms %s' % x for x in ('Brownfield.SRCWJ.wj_block0', 'Brownfield.SRCWJ.cares_whole_srcInRange',
                                                              'Brownfield.S2BS.wj_srcInRange_typed')) + '\n')
        red = ('/-\n  STATUS-vir row 801 stage S3d (PREDICTIONS-CARES-WHOLE-X86-S3D): the RED, GENERATED by tools/mk_cares_whole_s3d.py:\n'
               '  cares_whole_srcInRange\'s text whole, ONE change: the jump\'s state named with BitVec.ofInt 32 (dnsclass + 1) in its first\n'
               '  slot, where the entry converts dnsclass. Expected: ONE error, at the last `rfl` of the `exact` line.\n-/\n'
               'import Brownfield.S2B.SrcWj5\n\nnamespace Brownfield.SRCWJ.RT5\n'
               'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRCWJ\n'
               + top('cares_whole_srcInRange_d1', '(BitVec.ofInt 32 (dnsclass + 1))') + '\nend Brownfield.SRCWJ.RT5\n')
        files = [('Brownfield/S2B/SrcWj5.lean', green), ('attempts/SrcWj5Red.lean', red)]
    for rel, text in files:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        extra = ''
        if rel.endswith('Red.lean'):
            ls = text.split('\n')
            ex = [j for j, l in enumerate(ls) if 'exact jRWn (wj_block0 ' in l]
            extra = '; the red exact at line %d, its last rfl at column %d' % (ex[0] + 1, ls[ex[0]].rfind('rfl'))
        print('%s: %d lines, %d theorems%s' % (rel, text.count('\n'), len(re.findall(r'^theorem ', text, re.M)), extra))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
