#!/usr/bin/env python3
"""mk_code_uw.py — STATUS-vir row 830 step C (PRICE-UNESC-W-X86-WITNESS; PREDICTIONS-UNESC-W-X86-CODE): the W twin's x86 CODE
FACTS, and the two x86 statements with those facts DISCHARGED for every store.

`eTyUw` has no parameters, so `lower2T Γuw eTyUw []` is ONE closed program and each code fact (hbytes, hcanon, hNm, hNt at
ilen15 and base0) holds for every store. The c-ares whole's facts (CodeWj) held at one instance only.

usage: python3 -I tools/mk_code_uw.py [--outdir DIR]
  writes, each opened 'x':
  DIR/Brownfield/S2B/CodeUw.lean — namespace Brownfield.BBU: the probe's facts SPLICED (attempts/CodeUwProbe.lean, green at
      bf-926), the two needs' bounds replaced by the MEASURED values (read from logs/bf-926.log's `#eval` line, never typed);
      namespace Brownfield.S2BX: `unesc_w_x86j_value_code` and `unesc_w_x86j_out_code`, each X1's / X2's statement text with
      ilen := ilen15, base := base0, C := CUw, p := PUw, and the premises hCdef, hp, hC, hbytes, hNm, hNt, hcanon REMOVED and
      ONE premise added, `hbuf : <the larger need> ≤ Ly.bufN`; each proved by ONE application of X1 / X2.
  DIR/attempts/CodeUwRed.lean — the facts' namespace ALONE (no statement applies them, so no dependent red), ONE change:
      needTblUw's bound one under the measured need. Expected: ONE error, at needTblUw.
Every edit is asserted to occur exactly once.
DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS, not addresses, so the program
is not byte-for-byte sudo's caller.
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
TAG = ('  DECLARED (the helm\'s condition, @130,049,419): under --in-tag the caller\'s pointer array holds TAGS (0 NULL, j the\n'
       '  caller\'s string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo\'s caller.\n')


def refuse(msg):
    print('mk_code_uw: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def read(rel):
    return open(os.path.join(HERE, rel), encoding='utf-8').read()


def once(t, old, new):
    if t.count(old) != 1:
        refuse('anchor occurs %d times: %r' % (t.count(old), old[:80]))
    return t.replace(old, new)


def main(argv):
    outdir = HERE
    a = argv[1:]
    if a[:1] == ['--outdir'] and len(a) == 2:
        outdir = a[1]
    elif a:
        refuse('usage: [--outdir DIR]')
    # the measured needs: bf-926's #eval line `(main, [table…], n)`
    log = read('logs/bf-926.log')
    if 'saltbuild EXIT=0' not in log:
        refuse('bf-926 did not read EXIT=0')
    ev = re.findall(r'^\((\d+), \[([\d, ]*)\], (\d+)\)$', log, re.M)
    if len(ev) != 1:
        refuse('bf-926 carries %d #eval need lines' % len(ev))
    nmain = int(ev[0][0])
    ntbl = [int(x) for x in ev[0][1].split(',') if x.strip()]
    if len(ntbl) != int(ev[0][2]) or not ntbl:
        refuse('the table needs %s do not number %s' % (ntbl, ev[0][2]))
    tmax, need = max(ntbl), max([nmain] + ntbl)
    # the facts, spliced from the probe
    pr = read('attempts/CodeUwProbe.lean')
    i, j = pr.index('def CUw : S3.Ctx3 :='), pr.index('end Brownfield.BBU')
    facts = pr[i:j]
    facts = once(facts, 'theorem needMainUw : S3.needW (lower2T Γuw eTyUw []).1 ≤ 59 := by decide +kernel',
                 'theorem needMainUw : S3.needW (lower2T Γuw eTyUw []).1 ≤ %d := by decide +kernel' % nmain)
    facts = once(facts, 'theorem needTblUw : ∀ x ∈ (lower2T Γuw eTyUw []).2, S3.needW x.2 ≤ 59 := by decide +kernel',
                 'theorem needTblUw : ∀ x ∈ (lower2T Γuw eTyUw []).2, S3.needW x.2 ≤ %d := by decide +kernel' % tmax)
    # the corollaries, from X1's and X2's theorem texts
    tu = read('Brownfield/S2B/TransferUw.lean')
    qa = re.search(r'WV\.unesc_w_cvj_value ([^\n]*?) σ σf hP hd hwf\n', tu)
    if not qa:
        refuse('TransferUw\'s triple call was not found')
    args = qa.group(1) + ' σ σf hP hd hwf hpl hcl hNR hCR h1R h2R'
    opens = ''.join(l + '\n' for l in tu.split('\n') if l.startswith('open Brownfield.'))
    L2 = '(lower2T Γuw eTyUw [])'
    cors = []
    for rel, thm, doc in (('Brownfield/S2B/X86Uw.lean', 'unesc_w_x86j_value', 'X1'),
                          ('Brownfield/S2B/X86OutUw.lean', 'unesc_w_x86j_out', 'X2')):
        src = read(rel)
        s = src.index('theorem %s ' % thm)
        e = src.index(' := by\n', s)
        st = src[s:e]
        st = once(st, 'theorem %s ' % thm, 'theorem %s_code ' % thm)
        st = once(st, '    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}\n'
                      '    (hCdef : C = S3.ctxOfU ilen %(L)s.2 %(L)s.1 base)\n'
                      '    (hp : p = S3.lower3u ilen %(L)s.2 %(L)s.1 base)\n'
                      '    (hC : ∀ o, 1 ≤ ilen o)\n'
                      '    (hbytes : S3.bytes C (S3.allCode C %(L)s.2 %(L)s.1) < 2 ^ 64)\n'
                      '    (hNm : S3.needW %(L)s.1 ≤ Ly.bufN)\n'
                      '    (hNt : ∀ x ∈ %(L)s.2, S3.needW x.2 ≤ Ly.bufN)\n'
                      '    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)\n'
                      '    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))\n' % dict(L=L2),
                  '    {Ly : S3.Lay3} (hbuf : %d ≤ Ly.bufN)\n'
                  '    (hLy : Ly.Ok) (hretc : X86.canonical Ly.ret0 = true)\n'
                  '    (hstub : Ly.stubRet = base0 + BitVec.ofNat 64 (S3.bytes CUw (S3.stubHead CUw)))\n' % need)
        st = once(st, '(hrip : cpu.rip = base)', '(hrip : cpu.rip = base0)')
        st = once(st, 'S3.R3 C p Ly (.done ws, m\') (X86.runP p mm cpu)', 'S3.R3 CUw PUw Ly (.done ws, m\') (X86.runP PUw mm cpu)')
        n_runp = st.count('(X86.runP p mm cpu)')
        st = st.replace('(X86.runP p mm cpu)', '(X86.runP PUw mm cpu)')
        if st.count(' :\n    ∀ a σ\' w') != 1:
            refuse('%s\'s conclusion does not begin where expected' % thm)
        if re.search(r'[^A-Za-z0-9_.](C|p|ilen|base)[^A-Za-z0-9_]', st):
            refuse('%s_code still names C, p, ilen or base' % thm)
        body = ('  %s %s\n    (ilen := ilen15) (base := base0) (C := CUw) (p := PUw) rfl rfl (fun _ => (by decide : 1 ≤ 15))\n'
                '    hbytesUw (Nat.le_trans needMainUw (Nat.le_trans (by decide) hbuf)) (fun x hx => Nat.le_trans (needTblUw x hx) (Nat.le_trans (by decide) hbuf))\n'
                '    hLy hcanonUw hretc hstub hD hrip hlive\n' % (thm, args))
        dsc = ('/-- **%s_code.** %s\'s `%s` with its CODE premises DISCHARGED for every store: the program is closed, so at ilen15 and\n'
               '    base0 its bytes are under 2 ^ 40 (`hbytesUw`), every code address is canonical (`hcanonUw`), and its buffer needs\n'
               '    are %d (main) and %d (the table body): ONE premise `hbuf : %d ≤ Ly.bufN` replaces hNm and hNt. -/\n'
               % (thm, doc, thm, nmain, tmax, need))
        cors.append(dsc + st + ' :=\n' + body)
        print('%s_code: from %s; X86.runP rewritten %d time(s) beside R3' % (thm, rel, n_runp))
    head = ('/-\n  STATUS-vir row 830 step C (PREDICTIONS-UNESC-W-X86-CODE; GENERATED by tools/mk_code_uw.py, do not edit): sudo set_cmnd\'s\n'
            '  FIXED W twin\'s x86 CODE FACTS, CodeWj\'s form (row 805, BytesBound\'s generic bound) re-aimed at `eTyUw`, which has NO\n'
            '  parameters: one closed program, so each fact holds for EVERY store at ilen15 and base0. The facts are spliced from\n'
            '  attempts/CodeUwProbe.lean (bf-926); the needs, main %d and the table body %d, are bf-926\'s `#eval`. Then X1\'s and X2\'s\n'
            '  statements with the code premises discharged: `unesc_w_x86j_value_code`, `unesc_w_x86j_out_code`.\n' % (nmain, tmax)
            + TAG + '-/\n')
    lib = (head + 'import Brownfield.S2B.BytesBound\nimport Brownfield.S2B.X86OutUw\n\nnamespace Brownfield.BBU\n'
           'open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX Brownfield.BB\n\n' + facts + 'end Brownfield.BBU\n\n'
           'namespace Brownfield.S2BX\nopen VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.BBU\n'
           + opens + '\n' + '\n'.join(cors) + '\nend Brownfield.S2BX\n\n'
           + ''.join('#print axioms Brownfield.BBU.%s\n' % x for x in ('boundUw_lt', 'bytesUw_lt', 'hbytesUw', 'hcanonUw',
                                                                       'needMainUw', 'needTblUw'))
           + '#print axioms Brownfield.S2BX.unesc_w_x86j_value_code\n#print axioms Brownfield.S2BX.unesc_w_x86j_out_code\n')
    old = 'S3.needW x.2 ≤ %d := by decide +kernel' % tmax
    red = ('/-\n  STATUS-vir row 830 step C (PREDICTIONS-UNESC-W-X86-CODE): the RED, GENERATED by tools/mk_code_uw.py: CodeUw\'s facts\n'
           '  ALONE, ONE change: needTblUw\'s bound %d, one under the measured need %d. Expected: ONE error, at needTblUw.\n-/\n'
           % (tmax - 1, tmax) + 'import Brownfield.S2B.BytesBound\nimport Brownfield.S2B.X86OutUw\n\nnamespace Brownfield.BBU.R\n'
           'open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX Brownfield.BB\n\n'
           + once(facts, old, 'S3.needW x.2 ≤ %d := by decide +kernel' % (tmax - 1)) + 'end Brownfield.BBU.R\n')
    for rel, text in (('Brownfield/S2B/CodeUw.lean', lib), ('attempts/CodeUwRed.lean', red)):
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        ls = text.split('\n')
        extra = ''
        if rel.endswith('Red.lean'):
            extra = '; needTblUw on line(s) %s' % [n + 1 for n, l in enumerate(ls) if l.startswith('theorem needTblUw')]
        print('%s: %d lines%s' % (rel, text.count('\n'), extra))
    print('needs: main %d, table %s (n=%d); hbuf %d' % (nmain, ntbl, len(ntbl), need))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
