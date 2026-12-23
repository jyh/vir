#!/usr/bin/env python3
"""mk_unesc_w_x86.py — STATUS-vir row 828 stages X1/X2 (PRICE-UNESC-W-X86 §3; PREDICTIONS-UNESC-W-X86-X12): sudo set_cmnd's
FIXED W twin at x86. The c-ares whole's two x86 generators (tools/mk_cares_whole_x86.py, tools/mk_cares_whole_x86_out.py)
re-aimed at the W twin; their forms unchanged.

X1 `unesc_w_x86j_value` (S2B/X86Uw.lean): ONE application of S3.B.G.compile_x86_noovf and ONE rewrite by S12's
   `uw_value_typed`; `uw_noFaultPV` is S3's NoFaultP from unesc_w_cvj_value's safety half; stage 3's input is S3d's
   `uw_srcInRange_typed`, its four length bounds read off `Placed`.
X2 `unesc_w_x86j_out` (S2B/X86OutUw.lean): X1's text, binders unchanged, through G_mem (S3.B.G.compile_x86_mem): in the done
   branch, for EVERY region of the value triple's post (NewArgv, call, s1, s2), the CPU's 8-byte word at the region's cell i is
   the region's contents as that post states them: call the unescaped arguments joined by spaces (`put call …`), the other
   three unchanged. Each region is brought RIGHTMOST by a fixed sep_assoc'/sep_swap/sep_comm composition chosen by its position
   (positions 1–3 are the c-ares whole's; position 0 is `sep_comm hQ`), then read by row 803's `regionAt_right_cell` and
   `readback_cell`.

usage: python3 -I tools/mk_unesc_w_x86.py [--outdir DIR] [--probe]
  default: writes DIR/Brownfield/S2B/X86Uw.lean, DIR/attempts/X86UwRed.lean, DIR/Brownfield/S2B/X86OutUw.lean and
           DIR/attempts/X86OutUwRed.lean (each opened 'x').
  --probe: writes DIR/attempts/X86UwProbe.lean only: both theorems and the no-fault lemma in namespace .P (not of record).

CAPTURED, never typed (each from the named file; a capture that does not match refuses, rc 2):
- the hypotheses: `uw_value_typed`'s binder text (S2B/TransferUw.lean), first binder through `(hwf : …)`;
- the value: its first conjunct's right-hand side (`valOf w = valOf (<V>) ∧`);
- the triple's argument list: `WV.unesc_w_cvj_value <QA> σ σf hP hd hwf` in uw_value_typed's proof;
- the opens: TransferUw's `open Brownfield.<X> (…)` lines (card port-derive-opens);
- the cap order: `uw_lowerT_link`'s `instL 0 [...]` (and so the DriverCall list, each cap then its region length);
- each cap's region length and pre contents: hP's `RegionAt <cap> <len> <f>`; each post region and its contents: the store half's
  `RegionAt <cap> <len> <f>`;
- the statics' explicit binders (StaticsUw, TypedUw) and S3d's `uw_srcInRange_typed` binders (SrcUwT) are CHECKED.
DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string
s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller. Every generated header says so.
The reds: X1 swaps envRel_cap4's first two lookups; X2's call read-back claims the OLD contents (hP's call function).
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
TAG = ('  DECLARED (the helm\'s condition, @130,049,419): under --in-tag the caller\'s pointer array holds TAGS (0 NULL, j the\n'
       '  caller\'s string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo\'s caller.\n')


def refuse(msg):
    print('mk_unesc_w_x86: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def balanced(t, s):
    """t[s] == '('; the index just past its matching ')'."""
    if t[s] != '(':
        refuse('no parenthesis at %d' % s)
    d = 0
    for p in range(s, len(t)):
        if t[p] == '(':
            d += 1
        elif t[p] == ')':
            d -= 1
            if d == 0:
                return p + 1
    refuse('unbalanced at %d' % s)


def regions(seg):
    """[(cap, len, contents)] for each `RegionAt <cap> <len> <f>` in seg, contents a bare name or a balanced (…)."""
    out = []
    for m in re.finditer(r'RegionAt (\w+) (\w+) ', seg):
        st = m.end()
        if seg[st] == '(':
            out.append((m.group(1), m.group(2), seg[st:balanced(seg, st)]))
        else:
            out.append((m.group(1), m.group(2), re.match(r'\w+', seg[st:]).group(0)))
    return out


def read(rel):
    return open(os.path.join(HERE, rel), encoding='utf-8').read()


def main(argv):
    outdir, probe = HERE, '--probe' in argv
    a = [x for x in argv[1:] if x != '--probe']
    if a[:1] == ['--outdir'] and len(a) == 2:
        outdir = a[1]
    elif a:
        refuse('usage: [--outdir DIR] [--probe]')
    tu = read('Brownfield/S2B/TransferUw.lean')
    i = tu.index('theorem uw_value_typed ')
    j = tu.index('(a w : Atom₂)', i)
    binders = tu[i + len('theorem uw_value_typed '):j].strip()
    if not binders.endswith('(hwf : Store.WF (σ ⊎ σf))'):
        refuse('uw_value_typed\'s binders do not end at hwf')
    k = tu.index('valOf w = valOf (', j)
    s = k + len('valOf w = valOf ')
    V = tu[s:balanced(tu, s)]
    if not V.startswith('((.pair (.const (.bool true))'):
        refuse('the value is not the (true, …) pair: %s' % V[:60])
    qa = re.search(r'WV\.unesc_w_cvj_value ([^\n]*?) σ σf hP hd hwf\n', tu[i:])
    if not qa:
        refuse('uw_value_typed does not apply WV.unesc_w_cvj_value … σ σf hP hd hwf')
    QA = qa.group(1)
    opens = ''.join(l + '\n' for l in tu.split('\n') if l.startswith('open Brownfield.'))
    if 'open Brownfield.WV (' not in opens:
        refuse('TransferUw opens no Brownfield.WV names')
    li = re.search(r'theorem uw_lowerT_link \((\w+(?: \w+)*) : Int\) :\s*lowerT \(instL 0 \[([^\]]*)\]', tu, re.S)
    if not li:
        refuse('uw_lowerT_link was not found')
    ALL = li.group(1)
    caps = re.findall(r'\.const \(\.cap (\w+)\)', li.group(2))
    if ALL.split() != ['NewArgv', 'call', 's1', 's2'] or caps != ['s2', 's1', 'call', 'NewArgv']:
        refuse('the link takes (%s) with the instance list %s' % (ALL, caps))
    if not QA.startswith(ALL + ' '):
        refuse('the triple\'s arguments do not start with %s: %s' % (ALL, QA[:40]))
    hp = re.search(r'\(hP : \((.*?)\) σ\)', binders, re.S).group(1)
    pre = regions(hp)
    lens = {c: ln for c, ln, _ in pre}
    if [c for c, _, _ in pre] != ['NewArgv', 'call', 's1', 's2'] or set(lens) != set(caps):
        refuse('hP\'s regions %s are not the caps %s' % ([c for c, _, _ in pre], caps))
    k2 = tu.index('∃ σq, Store.Disj σq σf ∧ σ\' = σq ⊎ σf ∧', i)
    post = regions(tu[k2:tu.index(':= by', k2)])
    if [(c, ln) for c, ln, _ in post] != [(c, ln) for c, ln, _ in pre]:
        refuse('the post\'s regions %s are not hP\'s' % [(c, ln) for c, ln, _ in post])
    changed = [c for (c, _, f), (_, _, g) in zip(pre, post) if f != g]
    if changed != ['call']:
        refuse('the regions the post changes are %s, not [call]' % changed)
    inst = ', '.join('.const (.cap %s)' % c for c in caps)
    drv = ', '.join('scaleLay %s, BitVec.ofNat 64 %s' % (c, lens[c]) for c in caps)
    lk = {'NewArgv': 'hNR', 'call': 'hCR', 's1': 'h1R', 's2': 'h2R'}
    look_b = ' '.join('(%s : (σ ⊎ σf).R.lookup %s = some %s)' % (lk[c], c, lens[c]) for c, _, _ in pre)
    env = 'envRel_cap4 ' + ' '.join(lk[c] for c in caps)
    # S3d's input: uw_srcInRange_typed (NewArgv call s1 s2) (La Lc L1 L2) σ, the four lookups in that order, the four bounds
    su = read('Brownfield/S2B/SrcUwT.lean')
    ms = re.search(r'theorem uw_srcInRange_typed \(NewArgv call s1 s2 : Int\) \((\w+) (\w+) (\w+) (\w+) : Nat\) \(σ : Store\)\s*'
                   r'\(\w+ : σ\.R\.lookup NewArgv = some \1\) \(\w+ : σ\.R\.lookup call = some \2\) \(\w+ : σ\.R\.lookup s1 = some \3\)\s*'
                   r'\(\w+ : σ\.R\.lookup s2 = some \4\) \(\w+ : \1 ≤ 2 \^ 60\) \(\w+ : \2 ≤ 2 \^ 60\) \(\w+ : \3 ≤ 2 \^ 60\) '
                   r'\(\w+ : \4 ≤ 2 \^ 60\) :', su)
    if not ms:
        refuse('uw_srcInRange_typed\'s binders are not (NewArgv call s1 s2) (4 lengths) σ, 4 lookups, 4 bounds')
    order = ['NewArgv', 'call', 's1', 's2']
    src = ('uw_srcInRange_typed %s %s (σ ⊎ σf) %s\n      %s' %
           (ALL, ' '.join(lens[c] for c in order), ' '.join(lk[c] for c in order),
            ' '.join('(by have := hpl %s %s %s; omega)' % (c, lens[c], lk[c]) for c in order)))
    # the statics' explicit binders, CHECKED: five take none, two take the caps' names
    st, ty = read('Brownfield/S2B/StaticsUw.lean'), read('Brownfield/S2B/TypedUw.lean')
    for nm, want in (('uw_hT', ''), ('uw_typedB', ''), ('uw_wfB', ''), ('uw_fnOk', ''), ('uw_ok2', ''),
                     ('uw_good', ALL), ('uw_hlen', ALL)):
        srcf = st if re.search(r'theorem %s\b' % nm, st) else ty
        mm = re.search(r'theorem %s ?(\(([\w ]+) : Int\))? ?:' % nm, srcf)
        if not mm or ' '.join((mm.group(2) or '').split()) != want:
            refuse('%s does not take exactly (%s)' % (nm, want or 'nothing'))
    ET = 'eTyUw'
    L2 = '(lower2T Γuw %s [])' % ET
    base = 'Brownfield.S2BX' + ('.P' if probe else '')
    nofault = '''/-- S3's NoFaultP for the W twin's typed instance, from unesc_w_cvj_value's safety half over eWv' (X86Wj's text, the triple
    changed). -/
theorem uw_noFaultPV %(BIND)s :
    S3.NoFaultP [%(INST)s] %(ET)s (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := WV.unesc_w_cvj_value %(QA)s σ σf hP hd hwf
  have hns := s1_nostick (WV.eWv' %(ALL)s) (uw_frag_eWv' %(ALL)s) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← uw_lowerT_link %(ALL)s] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (uw_frag_typed %(ALL)s) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (uw_frag_typed %(ALL)s) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he
''' % dict(BIND=binders, INST=inst, ET=ET, QA=QA, ALL=ALL)
    value = '''/-- **unesc_w_x86j_value.** Every terminating source run of sudo set_cmnd's FIXED W twin's typed instance is matched, at some
    x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to `(true, 0)` (user_args
    not NULL), or by a resource exit; under unesc_w_cvj_value's hypotheses (the caller's tags, s1's and s2's first zeros, the
    heap region of sizeW's size) and the loader's facts. From G at the instance and ONE rewrite by uw_value_typed; stage 3's
    input is uw_srcInRange_typed, its four length bounds from `Placed`. -/
theorem unesc_w_x86j_value %(BIND)s
    (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    %(LOOK)s
    {ilen : X86.Op → Nat} {base : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen %(L2)s.2 %(L2)s.1 base)
    (hp : p = S3.lower3u ilen %(L2)s.2 %(L2)s.1 base)
    (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C %(L2)s.2 %(L2)s.1) < 2 ^ 64)
    (hNm : S3.needW %(L2)s.1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ %(L2)s.2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [%(DRV)s] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = base) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [%(INST)s] %(ET)s, σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel %(L2)s.2 scaleLay σ' uwTr
            (valOf %(V)s) ws) ∨
        (∃ j Wr, WN %(L2)s.2 j
            (.run %(L2)s.1 [%(DRV)s] [],
              scaleMem (σ ⊎ σf)) Wr ∧
          S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf Γuw [true, true, true, true] %(ET)s uwTr [%(INST)s] _
    uw_typedB uw_wfB uw_fnOk uw_ok2 (uw_hlen %(ALL)s) (uw_good %(ALL)s)
    uw_hT (%(ENV)s) (loader_ok hwf hpl hcl).1 (loader_ok hwf hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (uw_noFaultPV %(QA)s σ σf hP hd hwf)
    (%(SRC)s) a σ' w hs hwv
  rw [(uw_value_typed %(QA)s σ σf hP hd hwf a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩
''' % dict(BIND=binders, LOOK=look_b, L2=L2, DRV=drv, INST=inst, ET=ET, V=V, ALL=ALL, ENV=env, QA=QA, SRC=src)
    # X2: X1's theorem text, edited; every anchor asserted unique
    t = value

    def edit(old, new):
        nonlocal t
        if t.count(old) != 1:
            refuse('X2 anchor occurs %d times: %r' % (t.count(old), old[:70]))
        t = t.replace(old, new)
    edit('/-- **unesc_w_x86j_value.**', '/-- **unesc_w_x86j_out.** (unesc_w_x86j_value, carried, through G_mem) WITH THE OUTPUT: in the done '
         'branch the CPU\'s 8-byte words at every cell of the four regions are the contents the value triple\'s post states: '
         'call the unescaped arguments joined by spaces, NUL-ended; NewArgv, s1 and s2 unchanged.')
    edit('theorem unesc_w_x86j_value ', 'theorem unesc_w_x86j_out ')
    vr = re.search(r'          VIRC\.B\.VRel (.*?) ws\) ∨\n', t, re.S)
    if not vr:
        refuse('the VRel conjunct was not found')
    rb = ''
    for cap, ln, f in post:
        # each read-back PARENTHESISED (bf-835: a ∀ body extends to the right)
        rb += (' ∧\n          (∀ i : Nat, i < %s → (X86.runP p mm cpu).mem.readN (cellAddr (scaleLay %s) (BitVec.ofNat 64 i)) 8 =\n'
               '            BitVec.ofInt 64 (%s (%s + (i : Int))))' % (ln, cap, f, cap))
    edit(vr.group(0), vr.group(0)[:-len(') ∨\n')] + rb + ') ∨\n')
    edit('S3.B.G.compile_x86_noovf', 'S3.B.G.compile_x86_mem')
    rw = re.search(r'  rw \[\((uw_value_typed [^()]*)\)\.1\] at h\n  exact ⟨mm, h⟩\n', t)
    if not rw:
        refuse('the value rewrite was not found')
    # each region brought rightmost in A ∗ (B ∗ (C ∗ D)) (∗ is infixr)
    move = {0: 'sep_comm hQ', 1: 'sep_comm (sep_swap hQ)', 2: 'sep_assoc\' (sep_comm (sep_assoc\' (sep_assoc\' hQ)))',
            3: 'sep_assoc\' (sep_assoc\' hQ)'}
    proof = ('  obtain ⟨hval, σq, -, hσ\', hQ⟩ :=\n    %s\n  rw [hval] at h\n'
             '  rcases h with ⟨ws, m\', hR, hv, -, hm\', hRR⟩ | hres\n'
             '  · refine ⟨mm, .inl ⟨ws, m\', hR, hv%s⟩⟩\n' % (rw.group(1), ', fun i hi => ?_' * len(post)))
    for idx in range(len(post)):
        proof += ('    · obtain ⟨hRq, hHq⟩ := S3.B.G.regionAt_right_cell (σf := σf) (%s) hi\n'
                  '      rw [← hσ\'] at hRq hHq\n'
                  '      exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hi hHq\n' % move[idx])
    proof += '  · exact ⟨mm, .inr hres⟩\n'
    edit(rw.group(0), proof)
    out = t
    opens_line = ('open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB\n' + opens)
    imports1 = ('import Brownfield.S2B.X86Gen\nimport Brownfield.S2B.EnvUw\nimport Brownfield.S2B.SrcUwT\n'
                'import Brownfield.S2B.TransferUw\nimport Brownfield.NoStick\nimport Brownfield.StmtId\n')
    files = []
    if probe:
        text = ('/-\n  STATUS-vir row 828 X1/X2 PROBE (not of record; GENERATED by tools/mk_unesc_w_x86.py --probe): X86Uw\'s and\n'
                '  X86OutUw\'s texts in namespace .P, one build.\n' + TAG + '-/\n' + imports1 + 'import Brownfield.S2B.ReadBackT\n\n'
                'namespace %s\n' % base + opens_line + '\n' + nofault + '\n' + value + '\n' + out + '\nend %s\n' % base)
        files.append(('attempts/X86UwProbe.lean', text))
    else:
        x1 = ('/-\n  STATUS-vir row 828 stage X1 (PREDICTIONS-UNESC-W-X86-X12; GENERATED by tools/mk_unesc_w_x86.py, do not edit): sudo\n'
              '  set_cmnd\'s FIXED W twin\'s VALUE at x86, X86Wj\'s form. `uw_noFaultPV`: S3\'s NoFaultP for the typed instance from\n'
              '  unesc_w_cvj_value\'s safety half. `unesc_w_x86j_value`: ONE application of G and ONE rewrite by S12\'s `uw_value_typed`,\n'
              '  four caps (`envRel_cap4`), and stage 3\'s `uw_srcInRange_typed` (S3d) with its four length bounds from `Placed`. The\n'
              '  code-size facts (hbytes, hNm, hNt) stay hypotheses.\n' + TAG + '-/\n' + imports1 + '\n'
              'namespace %s\n' % base + opens_line + '\n' + nofault + '\n' + value + '\nend %s\n' % base)
        x1 += ''.join('\n#print axioms Brownfield.S2BX.%s' % x for x in ('uw_noFaultPV', 'unesc_w_x86j_value'))
        x1 += '\n#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.unesc_w_x86j_value\n'
        files.append(('Brownfield/S2B/X86Uw.lean', x1))
        # X1's RED: the theorem's text whole, ONE change: envRel_cap4's first two lookups swapped
        sw_ = env.split()
        new = '(%s %s %s %s %s)' % (sw_[0], sw_[2], sw_[1], sw_[3], sw_[4])
        if value.count('(%s)' % env) != 1:
            refuse('X1 red\'s anchor is not unique')
        r1 = value.replace('(%s)' % env, new).replace('theorem unesc_w_x86j_value ', 'theorem unesc_w_x86j_value_sw ')
        red1 = ('/-\n  STATUS-vir row 828 stage X1 (PREDICTIONS-UNESC-W-X86-X12): the RED, GENERATED by tools/mk_unesc_w_x86.py:\n'
                '  unesc_w_x86j_value\'s text whole, ONE change: envRel_cap4\'s first two lookups swapped. Expected: ONE error.\n-/\n'
                'import Brownfield.S2B.X86Uw\n\nnamespace Brownfield.S2BX.RX\n'
                'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX\n' + opens + '\n'
                + r1 + '\nend Brownfield.S2BX.RX\n')
        files.append(('attempts/X86UwRed.lean', red1))
        x2 = ('/-\n  STATUS-vir row 828 stage X2 (PREDICTIONS-UNESC-W-X86-X12; GENERATED by tools/mk_unesc_w_x86.py from X1\'s\n'
              '  unesc_w_x86j_value, binders unchanged; do not edit): sudo set_cmnd\'s FIXED W twin at x86 WITH ITS OUTPUT, through\n'
              '  G_mem: every cell of NewArgv, call, s1 and s2 read back (row 803\'s lemmas, four regions): call the unescaped\n'
              '  arguments joined by spaces, the other three unchanged.\n' + TAG + '-/\n'
              'import Brownfield.S2B.X86Uw\nimport Brownfield.S2B.ReadBackT\n\nnamespace %s\n' % base + opens_line + '\n' + out
              + '\nend %s\n' % base + '\n#print axioms Brownfield.S2BX.unesc_w_x86j_out\n')
        files.append(('Brownfield/S2B/X86OutUw.lean', x2))
        # X2's RED: the call read-back claims the OLD contents (hP's call function)
        fpost = dict((c, f) for c, _, f in post)['call']
        fpre = dict((c, f) for c, _, f in pre)['call']
        old = 'BitVec.ofInt 64 (%s (call + (i : Int)))' % fpost
        if out.count(old) != 1:
            refuse('X2 red\'s anchor is not unique')
        r2 = out.replace(old, 'BitVec.ofInt 64 (%s (call + (i : Int)))' % fpre).replace('theorem unesc_w_x86j_out ',
                                                                                        'theorem unesc_w_x86j_out_old ')
        red2 = ('/-\n  STATUS-vir row 828 stage X2 (PREDICTIONS-UNESC-W-X86-X12): the RED, GENERATED by tools/mk_unesc_w_x86.py:\n'
                '  unesc_w_x86j_out\'s text whole, ONE change: the call read-back claims the OLD contents %s (call + i).\n-/\n'
                'import Brownfield.S2B.X86OutUw\n\nnamespace Brownfield.S2BX.RO\n'
                'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX\n' % fpre + opens + '\n'
                + r2 + '\nend Brownfield.S2BX.RO\n')
        files.append(('attempts/X86OutUwRed.lean', red2))
    for rel, text in files:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        ls = text.split('\n')
        extra = ''
        if rel == 'attempts/X86UwRed.lean':
            extra = '; the swapped envRel_cap4 on line(s) %s' % [n + 1 for n, l in enumerate(ls) if 'envRel_cap4 h1R h2R' in l]
        if rel == 'attempts/X86OutUwRed.lean':
            extra = ('; the old-contents claim on line(s) %s; readback_cell lines %s' %
                     ([n + 1 for n, l in enumerate(ls) if 'BitVec.ofInt 64 (%s (call + (i : Int)))' % fpre in l],
                      [n + 1 for n, l in enumerate(ls) if 'exact S3.B.G.readback_cell' in l]))
        print('%s: %d lines%s' % (rel, text.count('\n'), extra))
    print('caps %s; driver [%s]; value %s; regions read back: %s; changed by the post: %s' %
          (caps, drv, V, ', '.join('%s (%s cells)' % (c, ln) for c, ln, _ in post), changed))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
