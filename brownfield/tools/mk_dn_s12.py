#!/usr/bin/env python3
"""mk_dn_s12.py — STATUS-vir row 849, stage S12 (PREDICTIONS-DN-S12): stages 1 and 2 of the S2B chain for musl v1.1.2's
__dn_expand over its HARDENED term (TL_dn_expand_fixed_mcvj.lean; cut_planner `dn_v2_j`), GENERATED, statements never typed.
Re-aimed from tools/mk_cares_whole_s12.py (row 801's split design) for the one thing that design did not meet:

PLAIN PARAMETERS (PRICE-MUSL-DN-X86 §1-§2). T's ONE-REGION rule passes the offsets `end` and `src` as integer constants INSIDE the
initial tuple, not through an `ofInt` letOp, so the split design's core `.app fix state` holds free variables and the kernel cannot
decide it. Here the typed term `eTyDn` is T's entry with each `ofInt` letOp annotated by its width and the app into the dispatcher
replaced by `.app dnFix (dnState en src)`; `dnCore` is its CLOSED twin `.app dnFix (dnState 0 0)`. Then:
- every fact about `dnCore` is decided by the KERNEL (`decide +kernel`): the checker, wfB, fnOk, ok2, the table bound;
- the `ofInt` parameters come off by S2B/LowerRetype's peels; the PLAIN ones by S2B/ConstIrr's constant-irrelevance family
  (`checkT_app_irr`, `wfB_app_irr`, `fnOk_app_irr`, `lower2T_app_irr_snd`, and `ok2_app_irr`, whose range test of the plain
  parameters becomes two `inRange` hypotheses), through `dnState_zero : zeroInts (dnState en src) = dnState 0 0` (rfl);
- every link to the L2 term by erasure and the stepper's normaliser, as row 801's.
The Transfer is from `DNV.dn_claim : DnClaim`, a `def … : Prop := ∀ …`, through ONE bridge declaration with explicit binders
(`dn_claim_x`), generated from DnClaim's own text. Env: EnvCv's generic `envRel_cap2` (two caps).
Writes, under DIR (default: this tree; files opened 'x', never overwritten):
  Brownfield/S2B/TypedDn.lean     stage 1: the typed term, its core's kernel facts, the derivation, the controls
  Brownfield/S2B/StaticsDn.lean   stage 2: ok2, the table bound, Good, the closed instance's normal form, the link to DNR.eD
  Brownfield/S2B/EnvDn.lean       stage 2: the noovf instance (envRel_cap2)
  Brownfield/S2B/TransferDn.lean  stage 2: the bridge, the link, the fragment facts, dn_claim onto the TYPED instance (value AND store)
  attempts/DnS12Probe.lean        the probe: dnCore's facts by the kernel at en = src = 0; the same check at a FREE en, src (RED:
                                  the kernel refuses a goal with free variables); the family turning that goal green
  attempts/S12DnReds.lean         THREE reds: dest claimed to keep its OLD contents gd; the link with base and dest swapped;
                                  the fixture's ok2 claimed irrelevant to its constant (no range test) at 2^63
READ, never typed: Γ₀ from the CAP-VAR header; the parameters, which are `ofInt`-wrapped (and their widths) and which are PLAIN,
from the entry; DnClaim's binders, hypotheses, precondition, instance and post; PostDn's body, with `o` replaced by the claim's
value; the result width from PostDn's value, cross-checked against sDn's retval slot; the opened DNV names, as the set of DNV
definitions the generated statements use. Refuses (rc 2) on any shape it does not expect.

usage: python3 -I tools/mk_dn_s12.py [--outdir DIR]
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TL = 'Brownfield/TL_dn_expand_fixed_mcvj.lean'
ENTRY = 'dn_expand_fixed_mcvj'
GJ = 'Brownfield/GreenDnJ.lean'
G4 = 'Brownfield/GreenDnJ4.lean'


def refuse(msg):
    print('mk_dn_s12: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def rd(p):
    return open(os.path.join(HERE, p), encoding='utf-8').read()


def tok(name):
    return re.compile(r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'])" % re.escape(name))


def once(text, old, new, what):
    if text.count(old) != 1:
        refuse('%s: the anchor occurs %d times' % (what, text.count(old)))
    return text.replace(old, new)


def balanced_groups(s):
    groups, depth, start = [], 0, None
    for k, ch in enumerate(s):
        if ch == '(':
            if depth == 0:
                start = k
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth == 0:
                groups.append(s[start:k + 1])
    if depth != 0:
        refuse('unbalanced parentheses in %r' % s[:80])
    return groups


def main(argv):
    outdir = HERE
    if argv[1:2] == ['--outdir'] and len(argv) == 3:
        outdir = argv[2]
    elif len(argv) > 1:
        refuse('usage: [--outdir DIR]')

    # ---- T's entry: Γ₀, the parameters, which are ofInt-wrapped and which PLAIN
    tl = rd(TL)
    hdr = re.search(r'Γ₀ = \[([^\]]*)\] \(index 0 first\)', tl)
    gamma = [g.strip()[4:] for g in hdr.group(1).split(',')] if hdr else refuse('no CAP-VAR header')
    ent = re.search(r'^def %s ((?:\(ARG_\w+ : Int\) ?)+): Code :=\n  (\(.*\))\n' % ENTRY, tl, re.M)
    if not ent:
        refuse('no entry def')
    params = re.findall(r'\(ARG_(\w+) : Int\)', ent.group(1))
    widths = re.findall(r'\(\.letOp \(\.m \(\.ofInt \.w(\d+)\)\) \[\(\.const \(\.int ARG_(\w+)\)\)\]', ent.group(2))
    wrapped = [p for _, p in widths]
    plain = [p for p in params if p not in wrapped]
    if [p for p in params if p in wrapped] != wrapped or not plain:
        refuse('the ofInt letOps do not convert a prefix-ordered subset of the parameters, or no parameter is plain')
    for p in plain:
        if ent.group(2).count('(.const (.int ARG_%s))' % p) != 1 or len(tok('ARG_' + p).findall(ent.group(2))) != 1:
            refuse('plain parameter %s is not exactly one integer constant of the entry' % p)
    print('Γ₀ (index 0 first):', gamma, '; parameters:', params, '; ofInt-wrapped (width, name):', widths, '; PLAIN:', plain)

    # ---- DnClaim's text (GreenDnJ.lean)
    gj = rd(GJ).split('\n')
    i = [k for k, l in enumerate(gj) if l == 'def DnClaim : Prop :=']
    if len(i) != 1:
        refuse('def DnClaim : Prop := found %d times' % len(i))
    i = i[0]
    bm = re.match(r'^  ∀ (.*),$', gj[i + 1])
    if not bm:
        refuse('DnClaim\'s binder line not in the expected shape')
    binders = bm.group(1)
    bgroups = balanced_groups(binders)
    bnames, int_groups = [], []
    for g in bgroups:
        gm = re.match(r'\(([\w ]+) : (.+)\)$', g)
        if not gm:
            refuse('a binder group does not parse: %r' % g)
        names = gm.group(1).split()
        bnames += names
        if gm.group(2) == 'Int':
            int_groups.append(names)
    if len(int_groups) != 2 or sorted(int_groups[0]) != sorted(gamma) or len(int_groups[1]) != len(params):
        refuse('DnClaim\'s Int binders %s are not the caps then the parameters' % int_groups)
    caps_claim, pnames = int_groups[0], int_groups[1]
    pmap = dict(zip(params, pnames))
    other_groups = [g for g in bgroups if not g.endswith(': Int)')]
    hm = re.match(r'^    (.*) →$', gj[i + 2])
    if not hm:
        refuse('DnClaim\'s hypothesis line not in the expected shape')
    hyps = [h.strip() for h in hm.group(1).split(' → ')]
    hnames = ['h' + h.split()[0] for h in hyps]
    if len(set(hnames)) != len(hnames):
        refuse('repeated hypothesis heads %s' % hnames)
    tm = re.match(r'^    Triple (\(.*\)) (\(DNR\.eD \(DNJ\.e_v2 (.*)\) (\w+) (\w+)\))$', gj[i + 3])
    if not tm:
        refuse('DnClaim\'s Triple line not in the expected shape')
    pre, inst, inst_p, inst_b, inst_d = tm.group(1), tm.group(2), tm.group(3).split(), tm.group(4), tm.group(5)
    if inst_p != pnames or [inst_b, inst_d] != caps_claim:
        refuse('DnClaim\'s instance %s is not eD (e_v2 params) caps' % inst)
    pm = re.match(r'^      \(PostDn (.*)\)$', gj[i + 4])
    if not pm or gj[i + 5].strip() != '':
        refuse('DnClaim\'s post line not in the expected shape (or the statement does not end there)')
    post_args = balanced_groups('(' + pm.group(1) + ')')[0][1:-1]
    k = post_args.index(' (')
    post_head, o_text = post_args[:k].split(), post_args[k + 1:]
    if not (o_text.startswith('(') and o_text.endswith(')')) or balanced_groups(o_text) != [o_text]:
        refuse('PostDn\'s last argument is not one group: %r' % o_text)
    # ---- PostDn's body, o replaced by the claim's value
    j = [k for k, l in enumerate(gj) if l.startswith('def PostDn (')]
    if len(j) != 1:
        refuse('def PostDn found %d times' % len(j))
    j = j[0]
    pdm = re.match(r'^def PostDn ((?:\([^)]*\) )+): Atom₂ → Assn :=$', gj[j])
    if not pdm:
        refuse('PostDn\'s signature not in the expected shape')
    pd_names = []
    for g in balanced_groups(pdm.group(1)):
        pd_names += re.match(r'\(([\w ]+) : ', g).group(1).split()
    if pd_names != post_head + ['o']:
        refuse('the claim\'s PostDn arguments %s are not PostDn\'s binders %s' % (post_head, pd_names))
    bodym = re.match(r'^  fun v σ => v = (.*) ∧ (\(.*\)) σ$', gj[j + 1])
    if not bodym:
        refuse('PostDn\'s body not in the expected shape')
    o_tok = tok('o')
    v0 = o_tok.sub(lambda _m: o_text, bodym.group(1))
    regions = o_tok.sub(lambda _m: o_text, bodym.group(2))
    wm = re.match(r'\.const \(\.bits \.w(\d+) ', v0)
    if not wm:
        refuse('the post value is not a bits constant')
    rw = wm.group(1)
    if not re.search(r'\(s_retval : BitVec %s\)' % rw, '\n'.join(gj)):
        refuse('sDn\'s retval slot is not BitVec %s' % rw)
    old_d = re.search(r'RegionAt %s \w+ (\(dnPut .*\))\)$' % inst_d, regions)
    if not old_d:
        refuse('dest\'s region in the post is not a dnPut over the old contents')
    gd_name = re.search(r'RegionAt %s \w+ (\w+)\)$' % inst_d, pre)
    if not gd_name:
        refuse('dest\'s region in the precondition does not name its contents')
    print('DnClaim: binders %s; hypotheses %s (named %s); result bits %s' % (bnames, hyps, hnames, rw))

    # ---- the DNV names the generated statements use (opened selectively, never the namespace)
    dnv_defs = set(re.findall(r'^(?:def|abbrev) (\w+)', '\n'.join(gj), re.M))
    used = ' '.join(hyps + [pre, regions, v0, 'PostDn'])
    opens = sorted(n for n in dnv_defs if tok(n).search(used))
    if 'PostDn' not in opens:
        refuse('PostDn not among the opened names')
    print('opened from Brownfield.DNV:', opens)

    g4 = rd(G4)
    if not re.search(r'^theorem eDn_eq \(base dest en src space : Int\) : DNR\.eD \(DNJ\.e_v2 en src space\) base dest =$', g4, re.M):
        refuse('GreenDnJ4\'s eDn_eq not in the expected shape')
    if not re.search(r'^theorem dn_claim : DnClaim := by$', g4, re.M):
        refuse('GreenDnJ4\'s dn_claim not found')

    def run(cmd):
        p = subprocess.run([sys.executable, '-I'] + cmd, capture_output=True, text=True, cwd=HERE)
        if p.returncode != 0:
            sys.stderr.write(p.stderr)
            refuse('%s rc %d' % (cmd[0], p.returncode))
        return p.stdout.rstrip('\n')

    pargs = ['%s=%s' % (p, pmap[p]) for p in params]
    opened = run(['tools/splice_entry.py', TL, ENTRY, 'FatDn'] + pargs)
    closed = run(['tools/splice_entry_cv.py', TL, ENTRY, 'FatDn'] + pargs + ['--'] + ['%s=%s' % (c, c) for c in gamma])

    def annotate(entry, what):
        parts = entry.split('] tunit (')
        if len(parts) != len(widths) + 1:
            refuse('%s: %d letOp annotations, expected %d' % (what, len(parts) - 1, len(widths)))
        out = parts[0]
        for (w, _), rest in zip(widths, parts[1:]):
            out += '] (.base (.bits .w%s)) (' % w + rest
        return out

    def core_split(entry, what):
        if entry.count('(.app FatDn ') != 1:
            refuse('%s: the app into FatDn occurs %d times' % (what, entry.count('(.app FatDn ')))
        k = entry.index('(.app FatDn ')
        depth = 0
        for j in range(k, len(entry)):
            if entry[j] == '(':
                depth += 1
            elif entry[j] == ')':
                depth -= 1
                if depth == 0:
                    break
        return entry[:k], entry[k + len('(.app FatDn '):j], entry[j + 1:]

    pre_o, state_o, post_o = core_split(annotate(opened, 'open entry'), 'open entry')
    pre_c, state_c, post_c = core_split(annotate(closed, 'closed entry'), 'closed entry')
    plain_n = [pmap[p] for p in plain]
    for nm in plain_n:
        if state_o.count('(.const (.int %s))' % nm) != 1 or len(tok(nm).findall(state_o)) != 1:
            refuse('the open state does not hold %s exactly once, as an integer constant' % nm)
        if tok(nm).search(pre_o + post_o):
            refuse('%s occurs outside the state' % nm)
    for p in wrapped:
        if tok(pmap[p]).search(state_o):
            refuse('ofInt parameter %s occurs in the state' % pmap[p])
    PL = ' '.join(plain_n)
    ZL = ' '.join(['0'] * len(plain_n))
    eTy_text = pre_o + '(.app dnFix (dnState %s))' % PL + post_o
    inst_text = pre_c + '(.app dnFix ' + state_c + ')' + post_c
    print('eTyDn: %d letOp annotation(s); the core cut out of the open entry (state %d characters) and the closed one (%d)'
          % (len(widths), len(state_o), len(state_c)))

    nb, ng = len(widths), len(gamma)
    P = ' '.join(pmap[p] for p in params)
    C = ' '.join(caps_claim)
    A = P + ' ' + C
    capsL = '[%s]' % ', '.join('.const (.cap %s)' % c for c in gamma)
    peel = lambda name: ', '.join([name] * nb)
    hin = ' '.join('(h%d : inRange %s = true)' % (k + 1, pmap[p]) for k, p in enumerate(params))
    hin_names = ' '.join('h%d' % (k + 1) for k in range(len(params)))
    hin_commas = ', '.join('h%d' % (k + 1) for k in range(len(params)))
    inr_plain = ' && '.join('inRange %s' % n for n in plain_n)
    d = {
        'prov': 'STATUS-vir row 849 stage S12 (PREDICTIONS-DN-S12; GENERATED by tools/mk_dn_s12.py, do not edit)',
        'P': P, 'A': A, 'C': C, 'PL': PL, 'ZL': ZL, 'capsL': capsL,
        'hdr_c': ', '.join('CAP_' + c for c in gamma),
        'tcaps': '[%s]' % ', '.join(['tcap'] * ng),
        'zeros': ' '.join(['0'] * len(params)),
        'big_wrapped': ' '.join('(2 ^ 63)' if p == wrapped[0] else '0' for p in params),
        'big_plain': ' '.join('(2 ^ 63)' if p == plain[0] else '0' for p in params),
        'plain_first': pmap[plain[0]],
        'wrapped_first': pmap[wrapped[0]] if wrapped else '-',
        'nest_app': '.letOp _ _ _ (' * nb + '.app _ x' + ')' * nb,
        'binds': ' :: '.join('.base (.bits .w%s)' % w for w, _ in reversed(widths)),
        'rw': rw, 'nb': nb, 'ng': ng, 'nbg': nb + ng,
        'maskT': '[%s]' % ', '.join(['true'] * ng), 'maskF': '[%s]' % ', '.join(['false'] * ng),
        'maskC': '[%s]' % ', '.join(['false'] * nb + ['true'] * ng),
        'state_o': state_o, 'eTy_text': eTy_text, 'inst_text': inst_text,
        'peels_check': peel('checkT_ofInt'), 'peels_wfB': peel('wfB_letOp_int'), 'peels_fnOk': peel('fnOk_letOp_int'),
        'peels_hT': peel('lower2T_letOp_int_snd'), 'peels_ok2': peel('ok2_letOp_int'),
        'hin': hin, 'hin_names': hin_names, 'hin_commas': hin_commas, 'inr_plain': inr_plain,
        'good_cases': ' | '.join(['rfl'] * ng),
        'widths_txt': ', '.join('%s w%s' % (pmap[p], w) for w, p in widths),
        'plain_txt': ', '.join(plain_n),
        'lens': ' '.join('L' + c for c in gamma),
        'lookups': ' '.join('(h%s : σ.R.lookup %s = some L%s)' % (c, c, c) for c in gamma),
        'run_args': ', '.join('scaleLay %s, BitVec.ofNat 64 L%s' % (c, c) for c in gamma),
        'env_h': ' '.join('h' + c for c in gamma),
        'binders': binders, 'other_groups': ' '.join(other_groups),
        'hyps_named': ' '.join('(%s : %s)' % (n, h) for n, h in zip(hnames, hyps)),
        'hnames': ' '.join(hnames), 'bnames': ' '.join(bnames),
        'pre': pre, 'inst': inst, 'post': '(PostDn %s)' % pm.group(1),
        'v0': v0, 'regions': regions, 'opens': ' '.join(opens),
        'swapped': '(DNR.eD (DNJ.e_v2 %s) %s %s)' % (' '.join(pnames), inst_d, inst_b),
    }
    if len(gamma) != 2 or nb != 1 or len(plain_n) != 2:
        refuse('this generator is written for two caps, one ofInt parameter and two plain ones (found %d, %d, %d)'
               % (len(gamma), nb, len(plain_n)))

    core_defs = '''/-- Γ₀ (T's `--cap-var` header): `[%(hdr_c)s]`, %(ng)d caps. -/
def Γdn : Ctx S₂ := %(tcaps)s

/-- The term's own argument tuple at the plain parameters 0: the atom the fix is applied to, under the `ofInt` bind. -/
def dnArg : Atom₂ :=
  match DNJ.e_v2 %(zeros)s with
  | %(nest_app)s => x
  | _ => .const .unit

/-- Γ₀ under the `ofInt` bind (index 0 first). -/
def Γdn1 : Ctx S₂ := %(binds)s :: Γdn

/-- The fix's argument type, `inferA` of that tuple (an integer constant's type does not depend on its value), and its result
  type `bits %(rw)s` (the default block returns retval). -/
def dnTa : Ty₂ := (inferA Γdn1 dnArg).getD tunit
def dnTr : Ty₂ := .base (.bits .w%(rw)s)

/-- T's dispatcher re-annotated (the fix's argument and result types, each binder by `retypeA`). Closed. -/
def dnFix : Atom₂ := retypeA (dnTa, dnTr) Γdn1 DNV.FatDn

/-- T's initial tuple (tools/splice_entry.py's output, never typed): the PLAIN parameters %(plain_txt)s are integer constants in it. -/
def dnState (%(PL)s : Int) : Atom₂ := %(state_o)s

/-- The closed twin: every plain parameter's constant zeroed. -/
theorem dnState_zero (%(PL)s : Int) : zeroInts (dnState %(PL)s) = dnState %(ZL)s := rfl

/-- The closed core: the app into the typed dispatcher at the twin. -/
def dnCore : Tm₂ := .app dnFix (dnState %(ZL)s)
''' % d
    d['core_defs'] = core_defs

    typed = '''/-
  %(prov)s: stage 1 for
  musl v1.1.2's __dn_expand over its hardened term (TL_dn_expand_fixed_mcvj.lean), by row 801's SPLIT DESIGN with PLAIN
  parameters. `eTyDn` is T's entry with its `ofInt` letOp annotated by its width and the app into the dispatcher replaced by
  `.app dnFix (dnState %(PL)s)`; T's ONE-REGION offsets %(plain_txt)s are integer constants INSIDE that tuple, so the core is not
  closed. `dnCore` is its closed twin (`dnState %(ZL)s`), whose facts the KERNEL decides (`decide +kernel`); the `ofInt` parameter
  comes off by S2B/LowerRetype's peel and the plain ones by S2B/ConstIrr's constant-irrelevance family. TWO caps
  (Γ₀ = [%(hdr_c)s]), one `ofInt` bind (%(widths_txt)s), a `bits %(rw)s` result. TypedS's store-capable checker,
  reused unchanged. ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.TypedS
import Brownfield.S2B.LowerRetype
import Brownfield.S2B.ConstIrr
import Brownfield.GreenDnJ

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT retypeA)
open Brownfield.S2BL

%(core_defs)s
/-- The typed lift: T's entry (tools/splice_entry.py's output) with its letOp annotated by its width and the app into the
  dispatcher at the PLAIN parameters. -/
def eTyDn (%(P)s : Int) : Tm₂ :=
  %(eTy_text)s

theorem FatDn_lower : lowerA DNV.FatDn = .code true %(entry)s_body := by
  unfold DNV.FatDn DNV.DlDn; simp only [lowerA, lowerT_raiseT]

theorem dnFix_lower : lowerA dnFix = lowerA DNV.FatDn := by
  unfold dnFix; exact lowerA_retypeA _ _ _

/-- The typed lift still lands on T's term: its erasure is T's entry, by the erasure lemmas (no evaluation of the body). -/
theorem lift_tyDn (%(P)s : Int) : lowerT (eTyDn %(P)s) = %(entry)s %(P)s := by
  unfold eTyDn dnState %(entry)s
  simp only [lowerT, lowerL, lowerA, dnFix_lower, FatDn_lower]

set_option maxRecDepth 200000 in
/-- The core's derivation, decided by the kernel. -/
theorem dnCore_check : checkT Γdn1 %(maskC)s dnCore dnTr = true := by decide +kernel

/-- The checker accepts the typed lift for every value of the parameters (the peel, the family, then the core). -/
theorem dn_check (%(P)s : Int) : checkT Γdn %(maskT)s (eTyDn %(P)s) dnTr = true := by
  unfold eTyDn
  rw [%(peels_check)s, checkT_app_irr (dnState_zero %(PL)s)]
  exact dnCore_check

/-- The derivation, for every value of the parameters. -/
theorem dn_typedB (%(P)s : Int) : HasTypeB Γdn %(maskT)s (eTyDn %(P)s) dnTr :=
  checkT_sound _ _ _ _ (dn_check %(P)s)

set_option maxRecDepth 200000 in
/-- Control (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlDn_untyped : checkT Γdn %(maskT)s (DNJ.e_v2 %(zeros)s) dnTr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlDn_pair : checkT Γdn %(maskT)s (eTyDn %(zeros)s) (.prod tbool tint) = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (c): crc32's checker, which refuses every store, REFUSES this term, so the store clause is load-bearing here. -/
theorem ctlDn_nostore : S2BT.checkT Γdn %(maskT)s (eTyDn %(zeros)s) dnTr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownDn_untracked : checkT Γdn %(maskF)s (eTyDn %(zeros)s) dnTr = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnCore_wfB : Tm.wfB %(nbg)d dnCore = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnCore_fnOk : Tm.fnOk dnCore = true := by decide +kernel

/-- C2's statics on the typed term (the peel, the family, then the core). -/
theorem dn_wfB (%(P)s : Int) : Tm.wfB %(ng)d (eTyDn %(P)s) = true := by
  unfold eTyDn
  rw [%(peels_wfB)s, wfB_app_irr (dnState_zero %(PL)s)]
  exact dnCore_wfB

theorem dn_fnOk (%(P)s : Int) : Tm.fnOk (eTyDn %(P)s) = true := by
  unfold eTyDn
  rw [%(peels_fnOk)s, fnOk_app_irr (dnState_zero %(PL)s)]
  exact dnCore_fnOk

end Brownfield.S2BS

#print axioms Brownfield.S2BS.dnState_zero
#print axioms Brownfield.S2BS.lift_tyDn
#print axioms Brownfield.S2BS.dnCore_check
#print axioms Brownfield.S2BS.dn_check
#print axioms Brownfield.S2BS.dn_typedB
#print axioms Brownfield.S2BS.ctlDn_untyped
#print axioms Brownfield.S2BS.ctlDn_pair
#print axioms Brownfield.S2BS.ctlDn_nostore
#print axioms Brownfield.S2BS.ownDn_untracked
#print axioms Brownfield.S2BS.dn_wfB
#print axioms Brownfield.S2BS.dn_fnOk
''' % dict(d, entry=ENTRY)

    statics = '''/-
  %(prov)s: stage 2's
  static premises of S2B's `compile_refines_noovf` for musl's typed term `eTyDn` (TypedDn), and its link to the term the L2
  proofs are about (`DNR.eD (DNJ.e_v2 …)`, GreenDnJ4's `eDn_eq`). The core's facts by the kernel; the `ofInt` parameter by its
  peel; the PLAIN parameters by S2B/ConstIrr's family, whose range test becomes their `inRange` hypotheses; the closed instance
  in normal form by the stepper's normaliser with `dnFix_subst`; the link by erasure.
-/
import Brownfield.S2B.TypedDn
import Brownfield.S2B.ComposeT
import Brownfield.GreenDnJ4
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BL

set_option maxRecDepth 200000 in
theorem dnCore_ok2 : Tm.ok2 dnCore = true := by decide +kernel

/-- The range test of the plain parameters, read off the tuple (every other integer constant in it is 0). -/
theorem intsInRange_dnState (%(PL)s : Int) : intsInRange (dnState %(PL)s) = (%(inr_plain)s) := by
  have h0 : inRange 0 = true := by decide
  simp only [dnState, intsInRange, h0, Bool.true_and, Bool.and_true]

/-- S2's constant-range test holds when every parameter is in range (the peel, the family's range test, then the core). -/
theorem dn_ok2 (%(P)s : Int) %(hin)s : Tm.ok2 (eTyDn %(P)s) = true := by
  unfold eTyDn
  rw [%(peels_ok2)s, ok2_app_irr (dnState_zero %(PL)s), intsInRange_dnState,
    show Tm.ok2 (.app dnFix (dnState %(ZL)s)) = true from dnCore_ok2]
  simp only [%(hin_commas)s, Bool.and_true, Bool.true_and]

set_option maxRecDepth 200000 in
/-- Control: the `ofInt` parameter (%(wrapped_first)s) out of range fails it. -/
theorem ctlDn_ok2_big : Tm.ok2 (eTyDn %(big_wrapped)s) = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control: a PLAIN parameter (%(plain_first)s) out of range fails it too: the family's range test is the compiler's. -/
theorem ctlDn_ok2_bigPlain : Tm.ok2 (eTyDn %(big_plain)s) = false := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnCore_hT : (lower2T Γdn1 dnCore []).2.length < 2 ^ 64 := by decide +kernel

/-- The table is in bound for every value of the parameters (the peel, the family, then the core). -/
theorem dn_hT (%(P)s : Int) : (lower2T Γdn (eTyDn %(P)s) []).2.length < 2 ^ 64 := by
  unfold eTyDn
  rw [%(peels_hT)s, lower2T_app_irr_snd (dnState_zero %(PL)s)]
  exact dnCore_hT

/-- The caps are good values, one per Γ₀ slot, in Γ₀'s order. -/
theorem dn_good (%(C)s : Int) : Good %(capsL)s := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with %(good_cases)s <;> exact ⟨rfl, rfl, rfl⟩

theorem dn_hlen (%(C)s : Int) : (%(capsL)s : List Atom₂).length = Γdn.length := rfl

set_option maxRecDepth 200000 in
theorem dnFix_wfB0 : Atom.wfB 0 dnFix = true := by decide +kernel

theorem dnFix_subst (k : Nat) (v : Atom₂) : Atom.subst dnFix k v = dnFix :=
  Atom.subst_wfB dnFix v (n := 0) dnFix_wfB0 (Nat.zero_le k)

/-- The closed instance S2B compiles, in normal form (the right-hand side is tools/splice_entry_cv.py's output, annotated as
  eTyDn, spliced by tools/mk_dn_s12.py, never typed). -/
theorem dn_inst_eq (%(A)s : Int) : instL 0 %(capsL)s (eTyDn %(P)s) =
    %(inst_text)s := by
  simp only [instL]; unfold eTyDn dnState; vnorm dnFix_subst

theorem dnFix_round : raiseA (lowerA dnFix) = DNV.FatDn := by
  rw [dnFix_lower, FatDn_lower]; rfl

/-- S2B's source instance and the L2 proofs' `DNR.eD (DNJ.e_v2 …)` differ only in annotations (erasure; no evaluation of the
  body). -/
theorem dn_link (%(A)s : Int) :
    raiseT (lowerT (instL 0 %(capsL)s (eTyDn %(P)s))) = %(inst)s := by
  rw [dn_inst_eq, DNV.eDn_eq]
  simp only [lowerT, lowerL, lowerA, raiseT, raiseL, raiseA, dnFix_round]

end Brownfield.S2BS

#print axioms Brownfield.S2BS.dnCore_ok2
#print axioms Brownfield.S2BS.intsInRange_dnState
#print axioms Brownfield.S2BS.dn_ok2
#print axioms Brownfield.S2BS.ctlDn_ok2_big
#print axioms Brownfield.S2BS.ctlDn_ok2_bigPlain
#print axioms Brownfield.S2BS.dn_hT
#print axioms Brownfield.S2BS.dn_good
#print axioms Brownfield.S2BS.dn_hlen
#print axioms Brownfield.S2BS.dn_inst_eq
#print axioms Brownfield.S2BS.dn_link
''' % d

    env = '''/-
  %(prov)s: three of S2B
  `compile_refines_noovf`'s four semantic premises for musl's typed instance, as EnvWj. `EnvRel` is TWO `VRel.cap`s, by EnvCv's
  generic `envRel_cap2`, in Γ₀'s order; `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a
  hypothesis here (stage 3). Every parameter's `inRange` is a hypothesis: the `ofInt` one by its peel, the PLAIN ones by
  S2B/ConstIrr's range test.
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsDn

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **dn_compile_noovf.** musl's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `bits %(rw)s`. The
    type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (Γ₀'s order); `Layout`/`MemRel` are `loader_ok`'s.
    Open: `hsrc`. -/
theorem dn_compile_noovf (%(A)s : Int) (%(lens)s : Nat) (σ : Store) %(hin)s
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) %(lookups)s
    (hsrc : SrcInRange (instL 0 %(capsL)s (eTyDn %(P)s), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 %(capsL)s (eTyDn %(P)s), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γdn (eTyDn %(P)s) []).2 n
          (.run (lower2T Γdn (eTyDn %(P)s) []).1 [%(run_args)s] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γdn (eTyDn %(P)s) []).2 scaleLay σ' dnTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γdn %(maskT)s (eTyDn %(P)s) dnTr %(capsL)s _
    (dn_typedB %(P)s) (dn_wfB %(P)s) (dn_fnOk %(P)s) (dn_ok2 %(P)s %(hin_names)s) (dn_hlen %(C)s) (dn_good %(C)s)
    (dn_hT %(P)s) (envRel_cap2 %(env_h)s) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.dn_compile_noovf
''' % d

    transfer_thm = '''/-- Every ⟶₂ run of S2B's typed instance that returns, returns DnClaim's value as `bits %(rw)s`, and leaves the two regions as
  DnClaim's post states them (base unchanged, dest holding the spec's cells over its old contents). DnClaim's hypotheses, named.
  Partial correctness only. ASSUMED (B1): end and src are offsets into base's region within its length. -/
theorem dn_value_typed (%(A)s : Int) %(other_groups)s
    %(hyps_named)s
    (σ σf : Store) (hP : %(pre)s σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 %(capsL)s (eTyDn %(P)s), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (%(v0)s : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        %(regions)s σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (dn_frag_typed %(A)s) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [dn_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (dn_frag_eD %(A)s) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := dn_claim_x %(bnames)s %(hnames)s σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩
''' % d
    d['transfer_thm'] = transfer_thm
    transfer = '''/-
  %(prov)s: stage 2, musl's
  L2 claim (`DNV.dn_claim : DnClaim`, GreenDnJ4) carried onto the TYPED instance that S2B's chain compiles, through S1, in
  TransferWj's form, the STORE included. `DnClaim` is a `def … : Prop := ∀ …`; `dn_claim_x` states it at explicit binders,
  generated from its own text. No ⟶₂ lemma is new. Partial correctness only. The link and the two fragment facts by the split
  design (erasure, the normaliser, the kernel).
-/
import Brownfield.S2B.StaticsDn
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.DNV (%(opens)s)

/-- The bridge: DnClaim at explicit binders (its text, generated; proved by DnClaim itself). -/
theorem dn_claim_x %(binders)s
    %(hyps_named)s :
    Triple %(pre)s %(inst)s
      %(post)s :=
  DNV.dn_claim %(bnames)s %(hnames)s

set_option maxRecDepth 200000 in
theorem dnFix_wfB%(nb)d : Atom.wfB %(nb)d dnFix = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnFix_fnOk : Atom.fnOk dnFix = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatDn_wfB%(nb)d : Atom.wfB %(nb)d DNV.FatDn = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatDn_fnOk : Atom.fnOk DNV.FatDn = true := by decide +kernel

/-- The typed instance and DnClaim's term have one IR program (erasure; no evaluation of the body). -/
theorem dn_lowerT_link (%(A)s : Int) :
    lowerT (instL 0 %(capsL)s (eTyDn %(P)s)) = lowerT %(inst)s := by
  rw [dn_inst_eq, DNV.eDn_eq]
  simp only [lowerT, lowerL, lowerA, dnFix_lower]

theorem dn_frag_typed (%(A)s : Int) : Fragment.ok (instL 0 %(capsL)s (eTyDn %(P)s)) = true := by
  rw [dn_inst_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, dnFix_wfB%(nb)d, dnFix_fnOk]
  rfl

theorem dn_frag_eD (%(A)s : Int) : Fragment.ok %(inst)s = true := by
  rw [DNV.eDn_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, FatDn_wfB%(nb)d, FatDn_fnOk]
  rfl

%(transfer_thm)s
end Brownfield.S2BS

#print axioms Brownfield.S2BS.dn_claim_x
#print axioms Brownfield.S2BS.dn_lowerT_link
#print axioms Brownfield.S2BS.dn_frag_typed
#print axioms Brownfield.S2BS.dn_frag_eD
#print axioms Brownfield.S2BS.dn_value_typed
''' % d

    probe = '''/-
  STATUS-vir row 849 stage S12 (PREDICTIONS-DN-S12): THE PROBE, GENERATED by tools/mk_dn_s12.py (its definitions are TypedDn's,
  from the same text, in a namespace of their own). P1-P5: the closed core's facts by the kernel at the plain parameters 0.
  R1, THE RED FIRST: the same check at a FREE %(PL)s, as row 801's design would state it, refused by the kernel's decision
  procedure (the goal holds free variables). G1: the constant-irrelevance family turns that goal green from P1.
-/
import Brownfield.S2B.TypedS
import Brownfield.S2B.LowerRetype
import Brownfield.S2B.ConstIrr
import Brownfield.GreenDnJ

namespace Brownfield.S2BS.DnP
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT retypeA)
open Brownfield.S2BL

%(core_defs)s
set_option maxRecDepth 200000 in
theorem p1_check : checkT Γdn1 %(maskC)s dnCore dnTr = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem p2_wfB : Tm.wfB %(nbg)d dnCore = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem p3_fnOk : Tm.fnOk dnCore = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem p4_ok2 : Tm.ok2 dnCore = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem p5_hT : (lower2T Γdn1 dnCore []).2.length < 2 ^ 64 := by decide +kernel

set_option maxRecDepth 200000 in
theorem r1_free (%(PL)s : Int) : checkT Γdn1 %(maskC)s (.app dnFix (dnState %(PL)s)) dnTr = true := by decide +kernel

theorem g1_family (%(PL)s : Int) : checkT Γdn1 %(maskC)s (.app dnFix (dnState %(PL)s)) dnTr = true := by
  rw [checkT_app_irr (dnState_zero %(PL)s)]
  exact p1_check

end Brownfield.S2BS.DnP

#print axioms Brownfield.S2BS.DnP.dnState_zero
#print axioms Brownfield.S2BS.DnP.p1_check
#print axioms Brownfield.S2BS.DnP.p4_ok2
#print axioms Brownfield.S2BS.DnP.p5_hT
#print axioms Brownfield.S2BS.DnP.g1_family
''' % d

    # the three reds, each one asserted edit of a green theorem's text (the third, the family's fixture)
    red1 = once(transfer_thm, regions, regions.replace(old_d.group(1), gd_name.group(1)), 'red 1 regions')
    red1 = once(red1, 'theorem dn_value_typed ', 'theorem dn_value_typed_oldD ', 'red 1 name')
    a0 = statics.index('/-- S2B\'s source instance and the L2 proofs\'')
    a1 = statics.index('\nend Brownfield.S2BS')
    link = statics[a0:a1]
    red2 = once(link, '= %s := by' % inst, '= %s := by' % d['swapped'], 'red 2 instance')
    red2 = once(red2, 'theorem dn_link ', 'theorem dn_link_capswap ', 'red 2 name')
    red3 = '''/-- The fixture's S2 range test claimed IRRELEVANT to its constant (ConstIrr's `ok2_app_irr` without its range conjunct),
  at a constant out of range. -/
theorem fx_ok2_norange : Tm.ok2 (fxIrr (2 ^ 63)) = Tm.ok2 (fxIrr 0) := by decide +kernel
'''
    red = '''/-
  STATUS-vir row 849 stage S12 (PREDICTIONS-DN-S12): the THREE REDS, GENERATED by tools/mk_dn_s12.py. (1) dn_value_typed_oldD:
  dest's region claimed to hold its OLD contents, where the program writes the spec's cells; expected ONE error, on its last
  `exact`. (2) dn_link_capswap: the link to DnClaim's term with base and dest swapped in eD's arguments; expected ONE error,
  inside the theorem (the normaliser leaves the two cap slots unequal). (3) fx_ok2_norange: ConstIrr's fixture with the range
  test dropped, at 2^63; expected ONE error, the kernel's decision `false`.
-/
import Brownfield.S2B.TransferDn

namespace Brownfield.S2BS.RD
open VIRC VIRL1 VIRL2
open Brownfield.S2BL
open Brownfield.DNV (%(opens)s)

%%s
%%s
%%s
end Brownfield.S2BS.RD
''' % d % (red1, red2, red3)

    outs = [('Brownfield/S2B/TypedDn.lean', typed), ('Brownfield/S2B/StaticsDn.lean', statics),
            ('Brownfield/S2B/EnvDn.lean', env), ('Brownfield/S2B/TransferDn.lean', transfer),
            ('attempts/DnS12Probe.lean', probe), ('attempts/S12DnReds.lean', red)]
    for rel, text in outs:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'x', encoding='utf-8').write(text)
        lines = text.split('\n')
        marks = [(k + 1, l.strip()[:30]) for k, l in enumerate(lines)
                 if re.match(r'theorem (dn_value_typed_oldD|dn_link_capswap|fx_ok2_norange|r1_free|g1_family) ', l)
                 or l.strip().startswith('exact ⟨hv.symm') or l.startswith('end Brownfield.S2BS.')]
        print('%s: %d lines%s' % (rel, text.count('\n'), ('; marks %s' % marks) if rel.startswith('attempts') else ''))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
