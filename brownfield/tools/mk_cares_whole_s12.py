#!/usr/bin/env python3
"""mk_cares_whole_s12.py — STATUS-vir row 801, stage S12 (PREDICTIONS-CARES-WHOLE-X86-S12): stages 1 and 2 of the S2B chain for the
whole of c-ares ares_create_query 1.12.0's hardened term, GENERATED, statements never typed.

usage: python3 -I tools/mk_cares_whole_s12.py [--outdir DIR]     (default DIR: this tree; files are opened 'x', never overwritten)

THE SPLIT DESIGN (bf-790: the template's elaborator-level `rfl`, TypedAvj's FT1 at this size, did not finish in 14 min). The typed
term `eTyWj` is DEFINED as T's entry with each `ofInt` letOp annotated by its width and the app into the dispatcher replaced by a
CLOSED core `wjCore = .app wjFix wjState`: `wjFix` is T's dispatcher (`WJ.FatWj`) re-annotated by `retypeA` (TypedAvj's
annotation, unchanged), `wjState` T's initial tuple. Then:
- every fact about the core is decided by the KERNEL (`decide +kernel`): the checker, wfB, fnOk, ok2, the table bound, and wfB /
  fnOk of the two fix atoms;
- the five parameters are taken off by S2B/LowerRetype's peels (`rw`), so no parameterised goal evaluates the body;
- every link to the L2 term is carried by erasure (`lowerT ∘ retypeT = lowerT`, `lowerT ∘ raiseT = id`) and the stepper's
  normaliser with `wjFix_subst`, never by an `rfl` over the body; the typed lift's erasure IS T's term (`lift_tyWj`).
Writes, under DIR:
  Brownfield/S2B/TypedWj.lean     stage 1: the split typed term, its core's kernel facts, the derivation, the controls
  Brownfield/S2B/StaticsWj.lean   stage 2: ok2, the table bound, Good, the closed instance's normal form, the link to WJ.eWj'
  Brownfield/S2B/EnvWj.lean       stage 2: a generic `envRel_cap4` (EnvCv's envRel_cap2 with four conses) and the noovf instance
  Brownfield/S2B/TransferWj.lean  stage 2: TransferFj's form: query_wj (GreenCaresWholeJTop) onto the TYPED instance, value AND store
  attempts/S12WjReds.lean         TWO reds: wj_value_typed's text with bufp's region claimed to hold its OLD contents gB, and
                                  wj_link's text with bufp and buflenp swapped in WJ.eWj''s arguments
READ, never typed:
- Γ₀'s order from the term's CAP-VAR header; the five parameters and each one's ofInt width from the entry's letOps (the bind
  types, index 0 first, are their reverse);
- eTyWj's text and the closed instance's normal form: tools/splice_entry.py's and splice_entry_cv.py's outputs (as in
  GreenCaresWholeJTop), each `tunit` letOp annotation replaced by its width's bits type (five, asserted) and the app into FatWj by
  the core (asserted once);
- the result type's width from query_wj's first post value `(.const (.bits .wN …`, cross-checked against sW's retval binder;
- query_wj's hypotheses (and their names, passed in order), its precondition and its four post values;
- PostW's region conjunction (GreenCaresWholeJ.lean), into which the last three post values are put for hC hB hL.
Refuses (rc 2) on any shape it does not expect."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TL = 'Brownfield/TL_cares_whole_mcvj.lean'
GJ = 'Brownfield/GreenCaresWholeJ.lean'
TOP = 'Brownfield/GreenCaresWholeJTop.lean'


def refuse(msg):
    print('mk_cares_whole_s12: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def rd(p):
    return open(os.path.join(HERE, p), encoding='utf-8').read()


def tok(name):
    return re.compile(r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'])" % re.escape(name))


def once(text, old, new, what):
    if text.count(old) != 1:
        refuse('%s: the anchor occurs %d times' % (what, text.count(old)))
    return text.replace(old, new)


def main(argv):
    outdir = HERE
    if argv[1:2] == ['--outdir']:
        outdir = argv[2]
    elif len(argv) > 1:
        refuse('usage: [--outdir DIR]')

    tl = rd(TL)
    hdr = re.search(r'Γ₀ = \[([^\]]*)\] \(index 0 first\)', tl)
    gamma = [g.strip()[4:] for g in hdr.group(1).split(',')] if hdr else refuse('no CAP-VAR header')
    ent = re.search(r'^def tl_cares_whole_mcvj ((?:\(ARG_\w+ : Int\) ?)+): Code :=\n  (\(.*\))\n', tl, re.M)
    if not ent:
        refuse('no entry def')
    params = re.findall(r'\(ARG_(\w+) : Int\)', ent.group(1))
    widths = re.findall(r'\(\.letOp \(\.m \(\.ofInt \.w(\d+)\)\) \[\(\.const \(\.int ARG_(\w+)\)\)\]', ent.group(2))
    if [w[1] for w in widths] != params:
        refuse('the ofInt letOps do not convert the parameters in order')
    print('Γ₀ (index 0 first):', gamma, '; parameters and widths:', widths)

    top = rd(TOP).split('\n')
    i = [k for k, l in enumerate(top) if l.startswith('theorem query_wj (')]
    if len(i) != 1:
        refuse('theorem query_wj ( found %d times' % len(i))
    i = i[0]
    sig = re.match(r'theorem query_wj \(([\w ]+) : Int\) \(Ln Lc : Nat\) \(fn gC gB gL : Int → Int\)$', top[i])
    if not sig:
        refuse('query_wj\'s first line not in the expected shape')
    args = sig.group(1).split()
    caps_arg = args[len(params):]
    if args[:len(params)] != params or sorted(caps_arg) != sorted(gamma):
        refuse('query_wj\'s explicit Int arguments %s are not the parameters then the caps' % args)
    t = [k for k in range(i, i + 12) if top[k].startswith('    Triple (')]
    if len(t) != 1:
        refuse('query_wj\'s Triple line found %d times' % len(t))
    t = t[0]
    hyps = '\n    '.join(l.strip() for l in top[i + 1:t])
    if not hyps.endswith(' :'):
        refuse('query_wj\'s hypotheses do not end with " :"')
    hyps = hyps[:-2]
    groups, depth, start = [], 0, None   # TOP-LEVEL binder groups only: `(Ln : Int)` inside a hypothesis is a cast
    for k, ch in enumerate(hyps):
        if ch == '(':
            if depth == 0:
                start = k
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0:
                groups.append(hyps[start:k + 1])
    if depth != 0 or not groups:
        refuse('query_wj\'s hypotheses do not parse into balanced groups')
    hnames = []
    for g in groups:
        gm = re.match(r'\((\w+) : ', g)
        if not gm:
            refuse('a hypothesis group has no single name: %r' % g[:60])
        hnames.append(gm.group(1))
    if len(set(hnames)) != len(hnames):
        refuse('repeated hypothesis names %s' % hnames)
    pre = top[t].strip()[len('Triple '):]
    inst = top[t + 1].strip()
    if inst != "(eWj' %s)" % ' '.join(args):
        refuse('query_wj\'s instance line is %r' % inst)
    if top[t + 2].strip() != '(PostW name call bufp buflenp Ln Lc fn':
        refuse('query_wj\'s PostW line not found')
    posts = [l.strip() for l in top[t + 3:t + 7]]
    if not posts[3].endswith(')) := by'):
        refuse('query_wj\'s fourth post value does not close the statement')
    posts[3] = posts[3][:-len(') := by')]
    wm = re.match(r'\(\.const \(\.bits \.w(\d+) ', posts[0])
    if not wm:
        refuse('the first post value is not a bits constant')
    rw = wm.group(1)
    print('query_wj: line %d; hypotheses %s; result width w%s; precondition %s' % (i + 1, hnames, rw, pre))

    gj = rd(GJ)
    if not re.search(r'\(s_retval : BitVec %s\)' % rw, gj):
        refuse('sW\'s retval slot is not BitVec %s' % rw)
    pw = re.search(r'^  fun v σ => v = v0 ∧ (\(RegionAt name Ln fn ∗ RegionAt call Lc hC ∗ RegionAt bufp 1 hB ∗ RegionAt buflenp 1 hL\)) σ$',
                   gj, re.M)
    if not pw:
        refuse('PostW\'s body not in the expected shape')
    regions = pw.group(1)
    for nm, val in zip(['hC', 'hB', 'hL'], posts[1:]):
        r = tok(nm)
        if len(r.findall(regions)) != 1:
            refuse('PostW: %s occurs %d times' % (nm, len(r.findall(regions))))
        regions = r.sub(lambda _m, v=val: v, regions)
    print('the final store\'s regions (PostW\'s, filled):', regions)

    def run(cmd):
        p = subprocess.run([sys.executable, '-I'] + cmd, capture_output=True, text=True, cwd=HERE)
        if p.returncode != 0:
            sys.stderr.write(p.stderr)
            refuse('%s rc %d' % (cmd[0], p.returncode))
        return p.stdout.rstrip('\n')

    opened = run(['tools/splice_entry.py', TL, 'tl_cares_whole_mcvj', 'FatWj'] + ['%s=%s' % (p, p) for p in params])
    closed = run(['tools/splice_entry_cv.py', TL, 'tl_cares_whole_mcvj', 'FatWj'] + ['%s=%s' % (p, p) for p in params]
                 + ['--'] + ['%s=%s' % (c, c) for c in gamma])

    def annotate(entry, what):
        parts = entry.split('] tunit (')
        if len(parts) != len(widths) + 1:
            refuse('%s: %d letOp annotations, expected %d' % (what, len(parts) - 1, len(widths)))
        out = parts[0]
        for (w, _), rest in zip(widths, parts[1:]):
            out += '] (.base (.bits .w%s)) (' % w + rest
        return out

    def core_split(entry, what):
        if entry.count('(.app FatWj ') != 1:
            refuse('%s: the app into FatWj occurs %d times' % (what, entry.count('(.app FatWj ')))
        k = entry.index('(.app FatWj ')
        depth = 0
        for j in range(k, len(entry)):
            if entry[j] == '(':
                depth += 1
            elif entry[j] == ')':
                depth -= 1
                if depth == 0:
                    break
        return entry[:k], entry[k + len('(.app FatWj '):j], entry[j + 1:]

    pre_o, state_o, post_o = core_split(annotate(opened, 'open entry'), 'open entry')
    eTy_text = pre_o + 'wjCore' + post_o
    pre_c, state_c, post_c = core_split(annotate(closed, 'closed entry'), 'closed entry')
    inst_text = pre_c + '(.app wjFix ' + state_c + ')' + post_c
    print('eTyWj: %d letOp annotations replaced; the core cut out of the open entry (state %d characters) and the closed one (%d)'
          % (len(widths), len(state_o), len(state_c)))

    nb = len(params)
    ng = len(gamma)
    peel = lambda name: ', '.join([name] * nb)
    d = {
        'prov': 'STATUS-vir row 801 stage S12 (PREDICTIONS-CARES-WHOLE-X86-S12; GENERATED by tools/mk_cares_whole_s12.py, do not edit)',
        'P': ' '.join(params), 'A': ' '.join(args), 'C': ' '.join(args[nb:]),
        'capsL': '[%s]' % ', '.join('.const (.cap %s)' % c for c in gamma),
        'hdr_c': ', '.join('CAP_' + c for c in gamma),
        'tcaps': '[%s]' % ', '.join(['tcap'] * ng),
        'zeros': ' '.join(['0'] * nb), 'zeros_rest': ' 0' * (nb - 1),
        'nest_app': '.letOp _ _ _ (' * nb + '.app _ x' + ')' * nb,
        'binds': ' :: '.join('.base (.bits .w%s)' % w for w, _ in reversed(widths)),
        'rw': rw, 'nb': nb, 'ng': ng, 'nbg': nb + ng,
        'mask4': '[%s]' % ', '.join(['true'] * ng), 'maskF': '[%s]' % ', '.join(['false'] * ng),
        'mask9': '[%s]' % ', '.join(['false'] * nb + ['true'] * ng),
        'state_o': state_o, 'eTy_text': eTy_text, 'inst_text': inst_text,
        'peels_check': peel('checkT_ofInt'), 'peels_wfB': peel('wfB_letOp_int'), 'peels_fnOk': peel('fnOk_letOp_int'),
        'peels_hT': peel('lower2T_letOp_int_snd'),
        'hin': ' '.join('(h%d : inRange %s = true)' % (k + 1, p) for k, p in enumerate(params)),
        'hin_names': ' '.join('h%d' % (k + 1) for k in range(nb)),
        'hin_commas': ', '.join('h%d' % (k + 1) for k in range(nb)),
        'good_cases': ' | '.join(['rfl'] * ng),
        'widths_txt': ', '.join('%s w%s' % (p, w) for w, p in widths),
        'lens': ' '.join('L' + c for c in gamma),
        'lookups': ' '.join('(h%s : σ.R.lookup %s = some L%s)' % (c, c, c) for c in gamma),
        'run_args': ', '.join('scaleLay %s, BitVec.ofNat 64 L%s' % (c, c) for c in gamma),
        'env_h': ' '.join('h' + c for c in gamma),
        'hyps': hyps, 'pre': pre, 'v0': posts[0], 'regions': regions, 'hnames': ' '.join(hnames),
    }

    typed = '''/-
  %(prov)s: stage 1 for
  the whole of c-ares ares_create_query 1.12.0's hardened term (TL_cares_whole_mcvj.lean), by THE SPLIT DESIGN (bf-790: the
  template's elaborator-level `rfl` did not finish its first declaration on this 323,692 B term in 14 min). `eTyWj` is T's entry
  with each `ofInt` letOp annotated by its width and the app into the dispatcher replaced by the closed core
  `wjCore = .app wjFix wjState`: `wjFix` is T's dispatcher re-annotated by `retypeA` (TypedAvj's annotation, unchanged), `wjState`
  T's initial tuple. Every fact about the core is decided by the KERNEL (`decide +kernel`); the five parameters are taken off by
  S2B/LowerRetype's peels; the typed lift's erasure is T's term by the erasure lemmas (`lift_tyWj`). FOUR caps
  (Γ₀ = [%(hdr_c)s]), FIVE `ofInt` binds (%(widths_txt)s), a `bits %(rw)s` result. TypedS's store-capable checker,
  reused unchanged.
-/
import Brownfield.S2B.TypedS
import Brownfield.S2B.LowerRetype
import Brownfield.GreenCaresWholeJ

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT retypeA)
open Brownfield.S2BL

/-- Γ₀ (T's `--cap-var` header): `[%(hdr_c)s]`, four caps. -/
def Γwj : Ctx S₂ := %(tcaps)s

/-- The term's own argument tuple: the atom the fix is applied to, under its five `ofInt` binds. -/
def wjArg : Atom₂ :=
  match WJ.eWj %(zeros)s with
  | %(nest_app)s => x
  | _ => .const .unit

/-- Γ₀ under the five binds (index 0 first: the last bound first). -/
def Γwj5 : Ctx S₂ := %(binds)s :: Γwj

/-- The fix's argument type: `inferA` of that tuple under the binds. Its result type is `bits %(rw)s`: the default block returns
  retval. -/
def wjTa : Ty₂ := (inferA Γwj5 wjArg).getD tunit
def wjTr : Ty₂ := .base (.bits .w%(rw)s)

/-- T's dispatcher re-annotated (the fix's argument and result types, each binder by `retypeA`). Closed. -/
def wjFix : Atom₂ := retypeA (wjTa, wjTr) Γwj5 WJ.FatWj

/-- T's initial tuple (tools/splice_entry.py's output, never typed). -/
def wjState : Atom₂ := %(state_o)s

/-- The closed core: the app into the typed dispatcher. -/
def wjCore : Tm₂ := .app wjFix wjState

/-- The typed lift: T's entry (tools/splice_entry.py's output) with each letOp annotated by its width and the core in place of
  the app into the dispatcher. -/
def eTyWj (%(P)s : Int) : Tm₂ :=
  %(eTy_text)s

theorem FatWj_lower : lowerA WJ.FatWj = .code true tl_cares_whole_mcvj_body := by
  unfold WJ.FatWj WJ.DlWj; simp only [lowerA, lowerT_raiseT]

theorem wjFix_lower : lowerA wjFix = lowerA WJ.FatWj := by
  unfold wjFix; exact lowerA_retypeA _ _ _

/-- The typed lift still lands on T's term: its erasure is T's entry, by the erasure lemmas (no evaluation of the body). -/
theorem lift_tyWj (%(P)s : Int) : lowerT (eTyWj %(P)s) = tl_cares_whole_mcvj %(P)s := by
  unfold eTyWj wjCore wjState tl_cares_whole_mcvj
  simp only [lowerT, lowerL, lowerA, wjFix_lower, FatWj_lower]

set_option maxRecDepth 200000 in
/-- The core's derivation, decided by the kernel. -/
theorem wjCore_check : checkT Γwj5 %(mask9)s wjCore wjTr = true := by decide +kernel

/-- The checker accepts the typed lift for every value of the five parameters (five peels, then the core). -/
theorem wj_check (%(P)s : Int) : checkT Γwj %(mask4)s (eTyWj %(P)s) wjTr = true := by
  unfold eTyWj
  rw [%(peels_check)s]
  exact wjCore_check

/-- The derivation, for every value of the five parameters. -/
theorem wj_typedB (%(P)s : Int) : HasTypeB Γwj %(mask4)s (eTyWj %(P)s) wjTr :=
  checkT_sound _ _ _ _ (wj_check %(P)s)

set_option maxRecDepth 200000 in
/-- Control (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlWj_untyped : checkT Γwj %(mask4)s (WJ.eWj %(zeros)s) wjTr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlWj_pair : checkT Γwj %(mask4)s (eTyWj %(zeros)s) (.prod tbool tint) = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (c): crc32's checker, which refuses every store, REFUSES this term, so the store clause is load-bearing here. -/
theorem ctlWj_nostore : S2BT.checkT Γwj %(mask4)s (eTyWj %(zeros)s) wjTr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownWj_untracked : checkT Γwj %(maskF)s (eTyWj %(zeros)s) wjTr = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem wjCore_wfB : Tm.wfB %(nbg)d wjCore = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem wjCore_fnOk : Tm.fnOk wjCore = true := by decide +kernel

/-- C2's statics on the typed term (five peels, then the core). -/
theorem wj_wfB (%(P)s : Int) : Tm.wfB %(ng)d (eTyWj %(P)s) = true := by
  unfold eTyWj
  rw [%(peels_wfB)s]
  exact wjCore_wfB

theorem wj_fnOk (%(P)s : Int) : Tm.fnOk (eTyWj %(P)s) = true := by
  unfold eTyWj
  rw [%(peels_fnOk)s]
  exact wjCore_fnOk

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyWj
#print axioms Brownfield.S2BS.wjCore_check
#print axioms Brownfield.S2BS.wj_typedB
#print axioms Brownfield.S2BS.ctlWj_untyped
#print axioms Brownfield.S2BS.ctlWj_pair
#print axioms Brownfield.S2BS.ctlWj_nostore
#print axioms Brownfield.S2BS.ownWj_untracked
#print axioms Brownfield.S2BS.wj_wfB
#print axioms Brownfield.S2BS.wj_fnOk
''' % d

    statics = '''/-
  %(prov)s: stage 2's
  static premises of S2B's `compile_refines_noovf` for the whole's typed term `eTyWj` (TypedWj), and its link to the term the L2
  proofs are about (`WJ.eWj'`, GreenCaresWholeJTop). The split design: the core's facts by the kernel, the parameters by
  peels, the closed instance in normal form by the stepper's normaliser with `wjFix_subst`, the link by erasure.
-/
import Brownfield.S2B.TypedWj
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresWholeJTop
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BL

set_option maxRecDepth 200000 in
theorem wjCore_ok2 : Tm.ok2 wjCore = true := by decide +kernel

/-- S2's constant-range test holds when the five parameters are in range (five peels, then the core). -/
theorem wj_ok2 (%(P)s : Int) %(hin)s : Tm.ok2 (eTyWj %(P)s) = true := by
  unfold eTyWj
  simp only [ok2_letOp_int, %(hin_commas)s, wjCore_ok2, Bool.and_true, Bool.true_and]

set_option maxRecDepth 200000 in
/-- Control: a dnsclass out of range fails it. -/
theorem ctlWj_ok2_big : Tm.ok2 (eTyWj (2 ^ 63)%(zeros_rest)s) = false := by decide +kernel

set_option maxRecDepth 200000 in
theorem wjCore_hT : (lower2T Γwj5 wjCore []).2.length < 2 ^ 64 := by decide +kernel

/-- The table is in bound for every value of the five parameters (five peels, then the core). -/
theorem wj_hT (%(P)s : Int) : (lower2T Γwj (eTyWj %(P)s) []).2.length < 2 ^ 64 := by
  unfold eTyWj
  rw [%(peels_hT)s]
  exact wjCore_hT

/-- The four caps are good values, one per Γ₀ slot, in Γ₀'s order. -/
theorem wj_good (%(C)s : Int) : Good %(capsL)s := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with %(good_cases)s <;> exact ⟨rfl, rfl, rfl⟩

theorem wj_hlen (%(C)s : Int) : (%(capsL)s : List Atom₂).length = Γwj.length := rfl

set_option maxRecDepth 200000 in
theorem wjFix_wfB0 : Atom.wfB 0 wjFix = true := by decide +kernel

theorem wjFix_subst (k : Nat) (v : Atom₂) : Atom.subst wjFix k v = wjFix :=
  Atom.subst_wfB wjFix v (n := 0) wjFix_wfB0 (Nat.zero_le k)

/-- The closed instance S2B compiles, in normal form (the right-hand side is tools/splice_entry_cv.py's output, annotated as
  eTyWj, spliced by tools/mk_cares_whole_s12.py, never typed). -/
theorem wj_inst_eq (%(A)s : Int) : instL 0 %(capsL)s (eTyWj %(P)s) =
    %(inst_text)s := by
  simp only [instL]; unfold eTyWj wjCore wjState; vnorm wjFix_subst

theorem wjFix_round : raiseA (lowerA wjFix) = WJ.FatWj := by
  rw [wjFix_lower, FatWj_lower]; rfl

/-- S2B's source instance and the L2 proofs' `eWj'` differ only in annotations (erasure; no evaluation of the body). -/
theorem wj_link (%(A)s : Int) :
    raiseT (lowerT (instL 0 %(capsL)s (eTyWj %(P)s))) = WJ.eWj' %(A)s := by
  rw [wj_inst_eq, WJ.eWj'_eq]
  simp only [lowerT, lowerL, lowerA, raiseT, raiseL, raiseA, wjFix_round]

end Brownfield.S2BS

#print axioms Brownfield.S2BS.wj_ok2
#print axioms Brownfield.S2BS.ctlWj_ok2_big
#print axioms Brownfield.S2BS.wj_hT
#print axioms Brownfield.S2BS.wj_good
#print axioms Brownfield.S2BS.wj_hlen
#print axioms Brownfield.S2BS.wj_inst_eq
#print axioms Brownfield.S2BS.wj_link
''' % d

    env = '''/-
  %(prov)s: three of S2B
  `compile_refines_noovf`'s four semantic premises for the whole's typed instance, as EnvFj. `EnvRel` is FOUR `VRel.cap`s, by
  `envRel_cap4` (EnvCv's generic envRel_cap2 with four conses; names no program), in Γ₀'s order; `Layout` and `MemRel` are the
  ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsWj

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- EnvRel for four cap parameters, at ANY table and layout (generic: names no program). -/
theorem envRel_cap4 {T : Table} {lay : Int → W} {σ : Store} {p q r s : Int} {n m k l : Nat}
    (hp : σ.R.lookup p = some n) (hq : σ.R.lookup q = some m) (hr : σ.R.lookup r = some k) (hs : σ.R.lookup s = some l) :
    VIRC.B.EnvRel T lay σ [tcap, tcap, tcap, tcap]
      ([(Atom.const (.cap p) : Atom₂), .const (.cap q), .const (.cap r), .const (.cap s)].map valOf)
      [lay p, BitVec.ofNat 64 n, lay q, BitVec.ofNat 64 m, lay r, BitVec.ofNat 64 k, lay s, BitVec.ofNat 64 l] := by
  have h := VIRC.B.EnvRel.cons (T := T) (lay := lay) (VIRC.B.VRel.cap (T := T) (lay := lay) hp)
    (VIRC.B.EnvRel.cons (VIRC.B.VRel.cap (T := T) (lay := lay) hq)
      (VIRC.B.EnvRel.cons (VIRC.B.VRel.cap (T := T) (lay := lay) hr)
        (VIRC.B.EnvRel.cons (VIRC.B.VRel.cap (T := T) (lay := lay) hs) .nil)))
  simpa [valOf, tcap] using h

/-- **wj_compile_noovf.** the whole's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every
    returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at
    `bits %(rw)s`. The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap4` (Γ₀'s order); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem wj_compile_noovf (%(A)s : Int) (%(lens)s : Nat) (σ : Store) %(hin)s
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) %(lookups)s
    (hsrc : SrcInRange (instL 0 %(capsL)s (eTyWj %(P)s), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 %(capsL)s (eTyWj %(P)s), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γwj (eTyWj %(P)s) []).2 n
          (.run (lower2T Γwj (eTyWj %(P)s) []).1 [%(run_args)s] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γwj (eTyWj %(P)s) []).2 scaleLay σ' wjTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γwj %(mask4)s (eTyWj %(P)s) wjTr %(capsL)s _
    (wj_typedB %(P)s) (wj_wfB %(P)s) (wj_fnOk %(P)s) (wj_ok2 %(P)s %(hin_names)s) (wj_hlen %(C)s) (wj_good %(C)s)
    (wj_hT %(P)s) (envRel_cap4 %(env_h)s) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.envRel_cap4
#print axioms Brownfield.S2BE.wj_compile_noovf
''' % d

    transfer_thm = '''/-- Every ⟶₂ run of S2B's typed instance that returns, returns query's code as `bits %(rw)s`, and leaves the four regions as
  query_wj's post states them (name unchanged, the heap region the query bytes, *bufp and *buflenp written). query_wj's
  hypotheses, verbatim. Partial correctness only. -/
theorem wj_value_typed (%(A)s : Int) (Ln Lc : Nat) (fn gC gB gL : Int → Int)
    %(hyps)s
    (σ σf : Store) (hP : %(pre)s σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 %(capsL)s (eTyWj %(P)s), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (%(v0)s : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        %(regions)s σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (wj_frag_typed %(A)s) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [wj_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (wj_frag_eWj' %(A)s) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := WJ.query_wj %(A)s Ln Lc fn gC gB gL %(hnames)s σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩
''' % d
    d['transfer_thm'] = transfer_thm
    transfer = '''/-
  %(prov)s: stage 2, the
  whole's L2 value from its top (`WJ.query_wj` over `eWj'`, GreenCaresWholeJTop) carried onto the TYPED instance that S2B's chain
  compiles, through S1, in TransferFj's form, the STORE included: a ⟶₂ `ret` of the typed instance is an IR `done` of its
  `lowerT` (`s1_refines`), which is `eWj'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eWj'` (`s1_converse`). No ⟶₂ lemma is
  new. Partial correctness only. The link and the two fragment facts by the split design (erasure, the normaliser, the kernel).
-/
import Brownfield.S2B.StaticsWj
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR)
open Brownfield.WJ (heapW)

set_option maxRecDepth 200000 in
theorem wjFix_wfB%(nb)d : Atom.wfB %(nb)d wjFix = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem wjFix_fnOk : Atom.fnOk wjFix = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatWj_wfB%(nb)d : Atom.wfB %(nb)d WJ.FatWj = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatWj_fnOk : Atom.fnOk WJ.FatWj = true := by decide +kernel

/-- The typed instance and `eWj'` have one IR program (erasure; no evaluation of the body). -/
theorem wj_lowerT_link (%(A)s : Int) :
    lowerT (instL 0 %(capsL)s (eTyWj %(P)s)) = lowerT (WJ.eWj' %(A)s) := by
  rw [wj_inst_eq, WJ.eWj'_eq]
  simp only [lowerT, lowerL, lowerA, wjFix_lower]

theorem wj_frag_typed (%(A)s : Int) : Fragment.ok (instL 0 %(capsL)s (eTyWj %(P)s)) = true := by
  rw [wj_inst_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, wjFix_wfB%(nb)d, wjFix_fnOk]
  rfl

theorem wj_frag_eWj' (%(A)s : Int) : Fragment.ok (WJ.eWj' %(A)s) = true := by
  rw [WJ.eWj'_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, FatWj_wfB%(nb)d, FatWj_fnOk]
  rfl

%(transfer_thm)s
end Brownfield.S2BS

#print axioms Brownfield.S2BS.wj_lowerT_link
#print axioms Brownfield.S2BS.wj_frag_typed
#print axioms Brownfield.S2BS.wj_frag_eWj'
#print axioms Brownfield.S2BS.wj_value_typed
''' % d

    # the two reds, each one asserted edit of a green theorem's text
    old_b = posts[2]
    if regions.count(old_b) != 1:
        refuse('red 1: bufp\'s contents occur %d times in the regions' % regions.count(old_b))
    red1 = once(transfer_thm, regions, regions.replace(old_b, 'gB'), 'red 1 regions')
    red1 = once(red1, 'theorem wj_value_typed ', 'theorem wj_value_typed_oldB ', 'red 1 name')
    a0 = statics.index('/-- S2B\'s source instance and the L2 proofs\' `eWj\'`')
    a1 = statics.index('\nend Brownfield.S2BS')
    link = statics[a0:a1]
    swapped = ' '.join(args[:nb] + [{'bufp': 'buflenp', 'buflenp': 'bufp'}.get(x, x) for x in args[nb:]])
    red2 = once(link, "= WJ.eWj' %s := by" % ' '.join(args), "= WJ.eWj' %s := by" % swapped, 'red 2 instance')
    red2 = once(red2, 'theorem wj_link ', 'theorem wj_link_capswap ', 'red 2 name')
    red = '''/-
  STATUS-vir row 801 stage S12 (PREDICTIONS-CARES-WHOLE-X86-S12): the TWO REDS, GENERATED by tools/mk_cares_whole_s12.py, each a
  green theorem's text whole with ONE change. (1) wj_value_typed_oldB: bufp's region claimed to hold its OLD contents gB, where
  the program writes query's tag; expected ONE error, on its last `exact`. (2) wj_link_capswap: the link to WJ.eWj' with bufp and
  buflenp swapped in eWj''s arguments; expected ONE error, inside the theorem (the normaliser leaves the two cap slots unequal).
-/
import Brownfield.S2B.TransferWj

namespace Brownfield.S2BS.RT
open VIRC VIRL1 VIRL2
open Brownfield.S2BL
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsR)
open Brownfield.WJ (heapW)

%s
%s
end Brownfield.S2BS.RT
''' % (red1, red2)

    outs = [('Brownfield/S2B/TypedWj.lean', typed), ('Brownfield/S2B/StaticsWj.lean', statics),
            ('Brownfield/S2B/EnvWj.lean', env), ('Brownfield/S2B/TransferWj.lean', transfer),
            ('attempts/S12WjReds.lean', red)]
    for rel, text in outs:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'x', encoding='utf-8').write(text)
        lines = text.split('\n')
        marks = [(k + 1, l.strip()[:28]) for k, l in enumerate(lines)
                 if l.startswith('theorem wj_value_typed_oldB') or l.startswith('theorem wj_link_capswap')
                 or l.strip().startswith('exact ⟨hv.symm') or l.startswith('end Brownfield.S2BS.RT')]
        print('%s: %d lines%s' % (rel, text.count('\n'), ('; marks %s' % marks) if rel.startswith('attempts') else ''))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
