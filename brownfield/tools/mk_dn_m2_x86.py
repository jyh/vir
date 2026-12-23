#!/usr/bin/env python3
"""mk_dn_m2_x86.py — STATUS-vir row 875 stages X1/X2 (PRICE-MUSL-M2-X86; PREDICTIONS-DN-M2-X86-X12): the agent-written musl fix
M2's __dn_expand hardened term at x86. tools/mk_dn_x86.py (v1.1.2's X1/X2, row 851) re-aimed at M2 by an EXACT ordered token rename
(30 rules: the S12/S3 module names TransferDnM2, EnvDnM2, StaticsDnM2, TypedDnM2, SrcDnM2T; the outputs X86DnM2, X86OutDnM2; every
captured declaration name dn_* → dnM2_*; eTyDn → eTyDnM2; the reds' namespaces RXM2, ROM2) and hand edits to the prose only. The
captures are unchanged and run against M2's files: M2's `dnM2_value_typed` carries two more binders, the fuel `(n : Nat)` and the
spec's result `(r : Int × List Int)`, and one more premise `hSpec : DNS.dnSpecM2 … n = some r`, which the binder capture takes
into both statements; its value is `r.1` and dest's post contents `dnPut dest r.2 gd` (captured). mk_dn_x86.py is not edited.
(v1.1.2's own lineage: tools/mk_unesc_w_x86.py re-aimed with the c-ares whole's PARAMETERISED form.)

X1 `dnM2_x86j_value` (S2B/X86DnM2.lean): ONE application of S3.B.G.compile_x86_noovf and ONE rewrite by S12's `dnM2_value_typed`;
   `dnM2_noFaultPV` is S3's NoFaultP from DnClaim's safety half (`dnM2_claim_x`, TransferDnM2); `dnM2_ranges` gives dnM2_ok2's three
   `inRange`s from DnClaim's own premises (B1, SpaceOK, MsgLen), so the statement carries NO range premise; two caps
   (`envRel_cap2`); stage 3's input is S3d's `dnM2_srcInRange_typed`, its two length bounds read off `Placed` (W's form; RESULTS-
   DN-X86-S3D ADDENDUM 1) and its offsets from B1 and MsgLen.
X2 `dnM2_x86j_out` (S2B/X86OutDnM2.lean): X1's text, binders unchanged, through G_mem (S3.B.G.compile_x86_mem): in the done branch,
   for BOTH regions of the value triple's post (base, dest), the CPU's 8-byte word at the region's cell i is the region's
   contents as that post states them: dest the spec's cells over its old contents (`dnPut dest (…).2 gd`), base unchanged. Each
   region is brought RIGHTMOST by a fixed composition chosen by its position in the two-conjunct post (position 0: `sep_comm hQ`,
   W's; position 1: `hQ` itself, already rightmost), then read by row 803's `regionAt_right_cell` and `readback_cell`.

usage: python3 -I tools/mk_dn_m2_x86.py [--outdir DIR] [--probe]
  default: writes DIR/Brownfield/S2B/X86DnM2.lean, DIR/attempts/X86DnM2Red.lean, DIR/Brownfield/S2B/X86OutDnM2.lean and
           DIR/attempts/X86OutDnM2Red.lean (each opened 'x'), and prints each red's predicted site `RED-SITE file L:C`.
  --probe: writes DIR/attempts/X86DnM2Probe.lean only: the three declarations and both theorems in namespace .P (not of record).

CAPTURED, never typed (each from the named file; a capture that does not match refuses, rc 2):
- the hypotheses: `dnM2_value_typed`'s binder text (S2B/TransferDnM2.lean), first binder through `(hwf : …)`, and from it the
  argument list that applies dnM2_value_typed (every binder's names, in order);
- the value: its first conjunct's right-hand side (`valOf w = valOf (<V>) ∧`), a `bits .w32` constant;
- the triple's argument list: `dnM2_claim_x <QA> σ σf hP hd hwf` in dnM2_value_typed's proof;
- the opens: TransferDnM2's `open Brownfield.<X> (…)` lines (card port-derive-opens);
- the closed term, the parameters and the cap order: `dnM2_lowerT_link`'s statement (`instL 0 [...] (eTyDnM2 …)` = `lowerT (<TERM>)`),
  and so the DriverCall list (each cap then its region length); `dnM2_frag_eD` is CHECKED to state Fragment.ok of that TERM;
- each cap's region length and pre contents: hP's `RegionAt <cap> <len> <f>`; each post region and its contents: the store
  half's `RegionAt <cap> <len> <f>`; the post must change dest only;
- G's context, ownership list and result type: EnvDnM2's `VIRC.B.compile_refines_noovf <Γ> <own> (<ET>) <Tr>`.
CHECKED: the statics' explicit binders (StaticsDnM2, TypedDnM2): four take the parameters, `dnM2_ok2` the parameters and one `inRange`
per parameter, `dnM2_good`/`dnM2_hlen` the caps; `envRel_cap2`'s two lookups (EnvCv); S3d's `dnM2_srcInRange_typed` binders (SrcDnM2T);
DnClaim's B1, SpaceOK and MsgLen abbreviations (GreenDnJ.lean), whose conjuncts `dnM2_ranges` and the stage-3 call project.
The reds: X1 swaps envRel_cap2's two lookups; X2's dest read-back claims the OLD contents (hP's dest function). Each red's site
is printed from the generated file's bytes: X1 the first swapped lookup's column (W's bf-922 measured 65:23 = that rule), X2 the
`hHq` of dest's `readback_cell` line (W's bf-924 measured 88:57 = that rule).
ASSUMED (B1, T's ONE-REGION rule) rides with every result: end and src are offsets into base's region within its length.
"""
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
TAG = '  ASSUMED (B1, T\'s ONE-REGION rule): end and src are offsets into base\'s region within its length.\n'


def refuse(msg):
    print('mk_dn_m2_x86: REFUSED, ' + msg, file=sys.stderr)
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


def binder_names(b):
    """Every explicit binder group's names, in order: `(x y : T) (h : U)` -> ['x', 'y', 'h']."""
    names, p = [], 0
    while p < len(b):
        if b[p] in ' \n':
            p += 1
            continue
        if b[p] != '(':
            refuse('a binder that is not explicit at %r' % b[p:p + 30])
        e = balanced(b, p)
        grp = b[p + 1:e - 1]
        if ' : ' not in grp:
            refuse('binder group without a type: %r' % grp[:40])
        names += grp.split(' : ', 1)[0].split()
        p = e
    return names


def read(rel):
    return open(os.path.join(HERE, rel), encoding='utf-8').read()


def line_col(text, needle, which=0):
    """1-based line, 0-based column of the `which`-th occurrence of needle."""
    pos = -1
    for _ in range(which + 1):
        pos = text.index(needle, pos + 1)
    ln = text.count('\n', 0, pos) + 1
    return ln, pos - (text.rfind('\n', 0, pos) + 1)


def main(argv):
    outdir, probe = HERE, '--probe' in argv
    a = [x for x in argv[1:] if x != '--probe']
    if a[:1] == ['--outdir'] and len(a) == 2:
        outdir = a[1]
    elif a:
        refuse('usage: [--outdir DIR] [--probe]')
    tu = read('Brownfield/S2B/TransferDnM2.lean')
    i = tu.index('theorem dnM2_value_typed ')
    j = tu.index('(a w : Atom₂)', i)
    binders = tu[i + len('theorem dnM2_value_typed '):j].strip()
    if not binders.endswith('(hwf : Store.WF (σ ⊎ σf))'):
        refuse('dnM2_value_typed\'s binders do not end at hwf')
    VA = ' '.join(binder_names(binders))
    if not VA.endswith(' σ σf hP hd hwf'):
        refuse('dnM2_value_typed\'s binder names do not end with σ σf hP hd hwf: %s' % VA)
    VA = VA[:-len(' σ σf hP hd hwf')]
    # the x86 statement's own binders and proof names: a captured binder of the same name would be SHADOWED by them (musl's
    # `base : Int` against the template's code base, which is therefore `xbase`); refused rather than renamed
    X86N = {'hpl', 'hcl', 'hbR', 'hdR', 'ilen', 'xbase', 'C', 'p', 'Ly', 'hCdef', 'hp', 'hC', 'hbytes', 'hNm', 'hNt', 'hLy',
            'hcanon', 'hretc', 'hstub', 'cpu', 'hD', 'hrip', 'hlive', 'a', "σ'", 'w', 'hs', 'hwv', 'mm', 'h', 'hval', 'σq', "hσ'",
            'hQ', 'ws', "m'", 'hR', 'hv', "hm'", 'hRR', 'hres', 'i', 'hi', 'hRq', 'hHq'}
    clash = sorted(X86N & set(VA.split() + ['σ', 'σf', 'hP', 'hd', 'hwf']))
    if clash:
        refuse('captured binder names collide with the x86 statement\'s own: %s' % clash)
    k = tu.index('valOf w = valOf (', j)
    s = k + len('valOf w = valOf ')
    V = tu[s:balanced(tu, s)]
    if not V.startswith('(.const (.bits .w32 '):
        refuse('the value is not a bits-32 constant: %s' % V[:60])
    qa = re.search(r'dnM2_claim_x ([^\n]*?) σ σf hP hd hwf\n', tu[i:])
    if not qa:
        refuse('dnM2_value_typed does not apply dnM2_claim_x … σ σf hP hd hwf')
    QA = qa.group(1)
    opens = ''.join(l + '\n' for l in tu.split('\n') if l.startswith('open Brownfield.'))
    if 'open Brownfield.DNV (' not in opens:
        refuse('TransferDnM2 opens no Brownfield.DNV names')
    li = re.search(r'theorem dnM2_lowerT_link \((\w+(?: \w+)*) : Int\) :\s*lowerT \(instL 0 \[([^\]]*)\] \((eTyDnM2 [\w ]+)\)\) = '
                   r'lowerT \((.*?)\) := by', tu)
    if not li:
        refuse('dnM2_lowerT_link was not found')
    ALL, caps, ET, TERM = li.group(1), re.findall(r'\.const \(\.cap (\w+)\)', li.group(2)), '(%s)' % li.group(3), li.group(4)
    P = li.group(3)[len('eTyDnM2 '):]
    if ALL.split() != ['en', 'src', 'space', 'base', 'dest'] or caps != ['dest', 'base'] or P.split() != ALL.split()[:3]:
        refuse('the link takes (%s) with the instance list %s at %s' % (ALL, caps, ET))
    CAPS = ' '.join(ALL.split()[3:])
    if 'theorem dnM2_frag_eD (%s : Int) : Fragment.ok (%s) = true' % (ALL, TERM) not in tu:
        refuse('dnM2_frag_eD does not state Fragment.ok (%s)' % TERM)
    if 'theorem dnM2_frag_typed (%s : Int) : Fragment.ok (instL 0 [%s] %s) = true' % (ALL, li.group(2), ET) not in tu:
        refuse('dnM2_frag_typed does not state the typed instance\'s Fragment.ok')
    if 'theorem dnM2_claim_x (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int)' not in tu:
        refuse('dnM2_claim_x\'s binders changed')
    hp = re.search(r'\(hP : \((.*?)\) σ\)', binders, re.S).group(1)
    pre = regions(hp)
    lens = {c: ln for c, ln, _ in pre}
    if [c for c, _, _ in pre] != ['base', 'dest'] or set(lens) != set(caps):
        refuse('hP\'s regions %s are not the caps %s' % ([c for c, _, _ in pre], caps))
    k2 = tu.index('∃ σq, Store.Disj σq σf ∧ σ\' = σq ⊎ σf ∧', i)
    post = regions(tu[k2:tu.index(':= by', k2)])
    if [(c, ln) for c, ln, _ in post] != [(c, ln) for c, ln, _ in pre]:
        refuse('the post\'s regions %s are not hP\'s' % [(c, ln) for c, ln, _ in post])
    changed = [c for (c, _, f), (_, _, g) in zip(pre, post) if f != g]
    if changed != ['dest']:
        refuse('the regions the post changes are %s, not [dest]' % changed)
    # G's context, ownership list and result type, from EnvDnM2's application of compile_refines_noovf
    ed = read('Brownfield/S2B/EnvDnM2.lean')
    gm = re.search(r'VIRC\.B\.compile_refines_noovf (\S+) (\[[^\]]*\]) \((eTyDnM2 [\w ]+)\) (\w+) ', ed)
    if not gm or '(%s)' % gm.group(3) != ET:
        refuse('EnvDnM2 does not apply compile_refines_noovf at %s' % ET)
    GAM, OWN, TR = gm.group(1), gm.group(2), gm.group(4)
    inst = ', '.join('.const (.cap %s)' % c for c in caps)
    drv = ', '.join('scaleLay %s, BitVec.ofNat 64 %s' % (c, lens[c]) for c in caps)
    lk = {'base': 'hbR', 'dest': 'hdR'}
    look_b = ' '.join('(%s : (σ ⊎ σf).R.lookup %s = some %s)' % (lk[c], c, lens[c]) for c, _, _ in pre)
    ev = read('Brownfield/S2B/EnvCv.lean')
    if not re.search(r'theorem envRel_cap2 \{T : Table\} \{lay : Int → W\} \{σ : Store\} \{p q : Int\} \{n m : Nat\}\s*'
                     r'\(hp : σ\.R\.lookup p = some n\) \(hq : σ\.R\.lookup q = some m\) :', ev):
        refuse('envRel_cap2 does not take exactly two lookups')
    env = 'envRel_cap2 ' + ' '.join(lk[c] for c in caps)
    # DnClaim's abbreviations, CHECKED: dnM2_ranges and the stage-3 call project their conjuncts
    gj = read('Brownfield/GreenDnJ.lean')
    for want in ('abbrev B1 (Lb : Nat) (en src : Int) : Prop := 0 ≤ src ∧ src ≤ en ∧ en ≤ (Lb : Int)\n',
                 'abbrev SpaceOK (Ld : Nat) (space : Int) : Prop := 0 ≤ space ∧ space < 2147483648 ∧ (Ld : Int) = space\n',
                 'abbrev MsgLen (en : Int) : Prop := en ≤ 65535\n'):
        if gj.count(want) != 1:
            refuse('GreenDnJ.lean does not define %s' % want.split(' :')[0])
    hb = re.search(r'\((\w+) : B1 (\w+) en src\) \((\w+) : SpaceOK (\w+) space\) \((\w+) : MsgLen en\)', binders)
    if not hb or hb.group(2) != lens['base'] or hb.group(4) != lens['dest']:
        refuse('dnM2_value_typed does not carry B1 at base\'s length, SpaceOK at dest\'s, MsgLen')
    HB1, HSP, HML = hb.group(1), hb.group(3), hb.group(5)
    # S3d's input: dnM2_srcInRange_typed (en src space base dest) (Lb Ld) σ, two lookups, two bounds, three offset facts
    su = read('Brownfield/S2B/SrcDnM2T.lean')
    if not re.search(r'theorem dnM2_srcInRange_typed \(en src space base dest : Int\) \((\w+) (\w+) : Nat\) \(σ : Store\)\s*'
                     r'\(\w+ : σ\.R\.lookup base = some \1\) \(\w+ : σ\.R\.lookup dest = some \2\) \(\w+ : \1 ≤ 2 \^ 60\) '
                     r'\(\w+ : \2 ≤ 2 \^ 60\)\s*\(\w+ : 0 ≤ src\) \(\w+ : src ≤ en\) \(\w+ : en ≤ 65535\) :', su):
        refuse('dnM2_srcInRange_typed\'s binders are not (5 Int) (2 lengths) σ, 2 lookups, 2 bounds, 3 offset facts')
    src = ('dnM2_srcInRange_typed %s %s %s (σ ⊎ σf) %s %s\n      %s %s.1 %s.2.1 %s' %
           (ALL, lens['base'], lens['dest'], lk['base'], lk['dest'],
            ' '.join('(by have := hpl %s %s %s; omega)' % (c, lens[c], lk[c]) for c in ('base', 'dest')), HB1, HB1, HML))
    # the statics' explicit binders, CHECKED
    st, ty = read('Brownfield/S2B/StaticsDnM2.lean'), read('Brownfield/S2B/TypedDnM2.lean')
    for nm, want in (('dnM2_hT', P), ('dnM2_typedB', P), ('dnM2_wfB', P), ('dnM2_fnOk', P), ('dnM2_good', CAPS), ('dnM2_hlen', CAPS)):
        srcf = st if re.search(r'theorem %s\b' % nm, st) else ty
        mm = re.search(r'theorem %s \(([\w ]+) : Int\) :' % nm, srcf)
        if not mm or ' '.join(mm.group(1).split()) != want:
            refuse('%s does not take exactly (%s : Int)' % (nm, want))
    ok = re.search(r'theorem dnM2_ok2 \(([\w ]+) : Int\) ((?:\(\w+ : inRange \w+ = true\) ?)+): Tm\.ok2 ', st)
    if not ok or ok.group(1) != P or re.findall(r'inRange (\w+) = true', ok.group(2)) != P.split():
        refuse('dnM2_ok2 does not take (%s) and one inRange per parameter' % P)
    RG = '(dnM2_ranges %s %s %s %s %s %s)' % (P, lens['base'], lens['dest'], HB1, HSP, HML)
    ok2 = '(dnM2_ok2 %s %s.1 %s.2.1 %s.2.2)' % (P, RG, RG, RG)
    base = 'Brownfield.S2BX' + ('.P' if probe else '')
    ranges = '''/-- DnClaim's own premises give `dnM2_ok2`'s three parameter ranges: 0 ≤ src ≤ en ≤ 65,535 (B1, MsgLen) and 0 ≤ space < 2^31
    (SpaceOK). So the x86 statements carry no `inRange` premise. -/
theorem dnM2_ranges (%(P)s : Int) (%(LB)s %(LD)s : Nat) (%(HB1)s : B1 %(LB)s en src) (%(HSP)s : SpaceOK %(LD)s space) (%(HML)s : MsgLen en) :
    inRange en = true ∧ inRange src = true ∧ inRange space = true := by
  obtain ⟨hs0, hs1, -⟩ := %(HB1)s
  obtain ⟨hp0, hp1, -⟩ := %(HSP)s
  have he : en ≤ 65535 := %(HML)s
  exact ⟨SR.inRange_of (by omega) (by omega), SR.inRange_of (by omega) (by omega), SR.inRange_of (by omega) (by omega)⟩
''' % dict(P=P, LB=lens['base'], LD=lens['dest'], HB1=HB1, HSP=HSP, HML=HML)
    nofault = '''/-- S3's NoFaultP for musl's typed instance, from DnClaim's safety half over its closed term (X86Uw's text, the triple
    changed). -/
theorem dnM2_noFaultPV %(BIND)s :
    S3.NoFaultP [%(INST)s] %(ET)s (σ ⊎ σf) := by
  obtain ⟨hsafe, hpost⟩ := dnM2_claim_x %(QA)s σ σf hP hd hwf
  have hns := s1_nostick (%(TERM)s) (dnM2_frag_eD %(ALL)s) (σ ⊎ σf) hsafe
    (fun a σ' hs => by obtain ⟨v, σq, hv, -⟩ := hpost a σ' hs; exact ⟨v, hv⟩)
  rw [← dnM2_lowerT_link %(ALL)s] at hns
  refine ⟨fun c hc hf => ?_, fun a σ' hs => ?_⟩
  · obtain ⟨n, c', ρ, k', σ'', hI, hst⟩ := (s1_refines _ (dnM2_frag_typed %(ALL)s) (σ ⊎ σf)).2.2.1 c hc hf
    obtain ⟨v, σv, he⟩ := hns n _ hI hst
    simp at he
  · cases hev : Atom.eval a with
    | some v => rfl
    | none =>
      obtain ⟨n, I, hI, hm⟩ := Brownfield.ST.src_reach hs (match_init _ (dnM2_frag_typed %(ALL)s) (σ ⊎ σf))
      obtain ⟨c', ρ, k', σ'', rfl, hst⟩ := match_ret_none hm rfl hev
      obtain ⟨v, σv, he⟩ := hns n _ hI hst
      simp at he
''' % dict(BIND=binders, INST=inst, ET=ET, QA=QA, ALL=ALL, TERM=TERM)
    L2 = '(lower2T %s %s [])' % (GAM, ET)
    value = '''/-- **dnM2_x86j_value.** Every terminating source run of the agent-written musl fix M2's __dn_expand hardened typed instance
    is matched, at some x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to the
    return value M2's spec gives (`bits 32` of r.1, at any fuel n at which the spec returns r), or by a resource exit; under
    DnClaimM2H's hypotheses (B1, SpaceOK, MsgLen, Bytes: the two regions base and dest; the spec's result) and the loader's facts. No parameter-range premise (`dnM2_ranges`). From G at the instance and ONE rewrite by dnM2_value_typed;
    stage 3's input is dnM2_srcInRange_typed, its two length bounds from `Placed`. -/
theorem dnM2_x86j_value %(BIND)s
    (hpl : Placed (σ ⊎ σf)) (hcl : CellsInR (σ ⊎ σf))
    %(LOOK)s
    {ilen : X86.Op → Nat} {xbase : W} {C : S3.Ctx3} {p : X86.Program} {Ly : S3.Lay3}
    (hCdef : C = S3.ctxOfU ilen %(L2)s.2 %(L2)s.1 xbase)
    (hp : p = S3.lower3u ilen %(L2)s.2 %(L2)s.1 xbase)
    (hC : ∀ o, 1 ≤ ilen o)
    (hbytes : S3.bytes C (S3.allCode C %(L2)s.2 %(L2)s.1) < 2 ^ 64)
    (hNm : S3.needW %(L2)s.1 ≤ Ly.bufN)
    (hNt : ∀ x ∈ %(L2)s.2, S3.needW x.2 ≤ Ly.bufN)
    (hLy : Ly.Ok) (hcanon : ∀ a i, p.at? a = some i → X86.canonical a = true) (hretc : X86.canonical Ly.ret0 = true)
    (hstub : Ly.stubRet = xbase + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    {cpu : X86.Cpu}
    (hD : S3.DriverCall Ly [%(DRV)s] (scaleMem (σ ⊎ σf)) cpu)
    (hrip : cpu.rip = xbase) (hlive : ∀ a, VIRBridge.Live (σ ⊎ σf) scaleLay a → Ly.live a) :
    ∀ a σ' w, Steps₂ (instL 0 [%(INST)s] %(ET)s, σ ⊎ σf) (.ret a, σ') → Atom.eval a = some w →
      ∃ mm, (∃ ws m', S3.R3 C p Ly (.done ws, m') (X86.runP p mm cpu) ∧
          VIRC.B.VRel %(L2)s.2 scaleLay σ' %(TR)s
            (valOf %(V)s) ws) ∨
        (∃ j Wr, WN %(L2)s.2 j
            (.run %(L2)s.1 [%(DRV)s] [],
              scaleMem (σ ⊎ σf)) Wr ∧
          S3.ResWhy Ly Wr.1 ∧ S3.ResExit Ly (X86.runP p mm cpu)) := by
  intro a σ' w hs hwv
  obtain ⟨mm, h⟩ := S3.B.G.compile_x86_noovf %(GAM)s %(OWN)s %(ET)s %(TR)s [%(INST)s] _
    (dnM2_typedB %(P)s) (dnM2_wfB %(P)s) (dnM2_fnOk %(P)s) %(OK2)s (dnM2_hlen %(CAPS)s) (dnM2_good %(CAPS)s)
    (dnM2_hT %(P)s) (%(ENV)s) (loader_ok hwf hpl hcl).1 (loader_ok hwf hpl hcl).2
    hCdef hp hC hbytes hNm hNt hLy hcanon hretc hstub hD hrip hlive
    (dnM2_noFaultPV %(VA)s σ σf hP hd hwf)
    (%(SRC)s) a σ' w hs hwv
  rw [(dnM2_value_typed %(VA)s σ σf hP hd hwf a w σ' hs hwv).1] at h
  exact ⟨mm, h⟩
''' % dict(BIND=binders, LOOK=look_b, L2=L2, DRV=drv, INST=inst, ET=ET, V=V, ALL=ALL, ENV=env, VA=VA, SRC=src, GAM=GAM,
           OWN=OWN, TR=TR, P=P, OK2=ok2, CAPS=CAPS)
    # X2: X1's theorem text, edited; every anchor asserted unique
    t = value

    def edit(old, new):
        nonlocal t
        if t.count(old) != 1:
            refuse('X2 anchor occurs %d times: %r' % (t.count(old), old[:70]))
        t = t.replace(old, new)
    edit('/-- **dnM2_x86j_value.**', '/-- **dnM2_x86j_out.** (dnM2_x86j_value, carried, through G_mem) WITH THE OUTPUT: in the done '
         'branch the CPU\'s 8-byte words at every cell of the two regions are the contents DnClaim\'s post states: dest the '
         'spec\'s cells over its old contents; base unchanged.')
    edit('theorem dnM2_x86j_value ', 'theorem dnM2_x86j_out ')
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
    rw = re.search(r'  rw \[\((dnM2_value_typed [^()]*)\)\.1\] at h\n  exact ⟨mm, h⟩\n', t)
    if not rw:
        refuse('the value rewrite was not found')
    # each region brought rightmost in A ∗ B (∗ is infixr): position 0 by sep_comm (W's), position 1 is already rightmost
    if len(post) != 2:
        refuse('the post has %d regions, the composition table has 2' % len(post))
    move = {0: 'sep_comm hQ', 1: 'hQ'}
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
    imports1 = ('import Brownfield.S2B.X86Gen\nimport Brownfield.S2B.EnvDnM2\nimport Brownfield.S2B.SrcDnM2T\n'
                'import Brownfield.S2B.TransferDnM2\nimport Brownfield.NoStick\nimport Brownfield.StmtId\n')
    files, sites = [], []
    if probe:
        text = ('/-\n  STATUS-vir row 875 X1/X2 PROBE (not of record; GENERATED by tools/mk_dn_m2_x86.py --probe): X86DnM2\'s and\n'
                '  X86OutDnM2\'s texts in namespace .P, one build.\n' + TAG + '-/\n' + imports1 + 'import Brownfield.S2B.ReadBackT\n\n'
                'namespace %s\n' % base + opens_line + '\n' + ranges + '\n' + nofault + '\n' + value + '\n' + out
                + '\nend %s\n' % base)
        files.append(('attempts/X86DnM2Probe.lean', text))
    else:
        x1 = ('/-\n  STATUS-vir row 875 stage X1 (PREDICTIONS-DN-M2-X86-X12; GENERATED by tools/mk_dn_m2_x86.py, do not edit): the agent-\n'
              '  written musl fix M2\'s __dn_expand hardened term\'s VALUE at x86 (at any fuel at which its spec returns r), X86Uw\'s form with the c-ares whole\'s parameters. `dnM2_ranges`:\n'
              '  dnM2_ok2\'s three ranges from DnClaim\'s premises. `dnM2_noFaultPV`: S3\'s NoFaultP for the typed instance from\n'
              '  DnClaim\'s safety half. `dnM2_x86j_value`: ONE application of G and ONE rewrite by S12\'s `dnM2_value_typed`, two caps\n'
              '  (`envRel_cap2`), and stage 3\'s `dnM2_srcInRange_typed` (S3d) with its two length bounds from `Placed`. The\n'
              '  code-size facts (hbytes, hNm, hNt) stay hypotheses.\n' + TAG + '-/\n' + imports1 + '\n'
              'namespace %s\n' % base + opens_line + '\n' + ranges + '\n' + nofault + '\n' + value + '\nend %s\n' % base)
        x1 += ''.join('\n#print axioms Brownfield.S2BX.%s' % x for x in ('dnM2_ranges', 'dnM2_noFaultPV', 'dnM2_x86j_value'))
        x1 += '\n#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.dnM2_x86j_value\n'
        files.append(('Brownfield/S2B/X86DnM2.lean', x1))
        # X1's RED: the theorem's text whole, ONE change: envRel_cap2's two lookups swapped
        sw_ = env.split()
        new = '(%s %s %s)' % (sw_[0], sw_[2], sw_[1])
        if value.count('(%s)' % env) != 1:
            refuse('X1 red\'s anchor is not unique')
        r1 = value.replace('(%s)' % env, new).replace('theorem dnM2_x86j_value ', 'theorem dnM2_x86j_value_sw ')
        red1 = ('/-\n  STATUS-vir row 875 stage X1 (PREDICTIONS-DN-M2-X86-X12): the RED, GENERATED by tools/mk_dn_m2_x86.py:\n'
                '  dnM2_x86j_value\'s text whole, ONE change: envRel_cap2\'s two lookups swapped. Expected: ONE error.\n-/\n'
                'import Brownfield.S2B.X86DnM2\n\nnamespace Brownfield.S2BX.RXM2\n'
                'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX\n' + opens + '\n'
                + r1 + '\nend Brownfield.S2BX.RXM2\n')
        files.append(('attempts/X86DnM2Red.lean', red1))
        ln, col = line_col(red1, new)
        sites.append(('attempts/X86DnM2Red.lean', ln, col + 1 + len(sw_[0]) + 1, new))
        x2 = ('/-\n  STATUS-vir row 875 stage X2 (PREDICTIONS-DN-M2-X86-X12; GENERATED by tools/mk_dn_m2_x86.py from X1\'s dnM2_x86j_value,\n'
              '  binders unchanged; do not edit): the agent-written musl fix M2\'s __dn_expand hardened term at x86 WITH ITS\n'
              '  OUTPUT, through G_mem: every cell of base and dest read back (row 803\'s lemmas, two regions): dest the spec\'s cells over its old\n'
              '  contents, base unchanged.\n' + TAG + '-/\n'
              'import Brownfield.S2B.X86DnM2\nimport Brownfield.S2B.ReadBackT\n\nnamespace %s\n' % base + opens_line + '\n' + out
              + '\nend %s\n' % base + '\n#print axioms Brownfield.S2BX.dnM2_x86j_out\n')
        files.append(('Brownfield/S2B/X86OutDnM2.lean', x2))
        # X2's RED: the dest read-back claims the OLD contents (hP's dest function)
        fpost = dict((c, f) for c, _, f in post)['dest']
        fpre = dict((c, f) for c, _, f in pre)['dest']
        old = 'BitVec.ofInt 64 (%s (dest + (i : Int)))' % fpost
        if out.count(old) != 1:
            refuse('X2 red\'s anchor is not unique')
        r2 = out.replace(old, 'BitVec.ofInt 64 (%s (dest + (i : Int)))' % fpre).replace('theorem dnM2_x86j_out ',
                                                                                        'theorem dnM2_x86j_out_old ')
        red2 = ('/-\n  STATUS-vir row 875 stage X2 (PREDICTIONS-DN-M2-X86-X12): the RED, GENERATED by tools/mk_dn_m2_x86.py:\n'
                '  dnM2_x86j_out\'s text whole, ONE change: the dest read-back claims the OLD contents %s (dest + i).\n-/\n'
                'import Brownfield.S2B.X86OutDnM2\n\nnamespace Brownfield.S2BX.ROM2\n'
                'open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX\n' % fpre + opens + '\n'
                + r2 + '\nend Brownfield.S2BX.ROM2\n')
        files.append(('attempts/X86OutDnM2Red.lean', red2))
        # dest is post position 1: its readback_cell is the second; the site is that line's hHq
        rbl = 'exact S3.B.G.readback_cell hR hm\' hRR hlive hRq hi hHq'
        if red2.count(rbl) != 2:
            refuse('X2 red: %d readback_cell lines' % red2.count(rbl))
        ln2, col2 = line_col(red2, rbl, [c for c, _, _ in post].index('dest'))
        sites.append(('attempts/X86OutDnM2Red.lean', ln2, col2 + rbl.index('hHq'), 'dest\'s readback_cell'))
    for rel, text in files:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        print('%s: %d lines' % (rel, text.count('\n')))
    for rel, ln, col, what in sites:
        print('RED-SITE %s %d:%d (%s)' % (rel, ln, col, what))
    print('caps %s; driver [%s]; value %s; regions read back: %s; changed by the post: %s' %
          (caps, drv, V, ', '.join('%s (%s cells)' % (c, ln) for c, ln, _ in post), changed))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
