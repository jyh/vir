#!/usr/bin/env python3
"""mk_dn_m2_s12.py — STATUS-vir row 873, stage S12 (PREDICTIONS-DN-M2-S12): stages 1 and 2 of the S2B chain for the
agent-written musl fix M2 (`__dn_expand`, v1.1.1 patched) over its HARDENED term (TL_dn_expand_m2_mcvj.lean; cut_planner
`dn_m2_j`), GENERATED, statements never typed. RE-AIMED from tools/mk_dn_s12.py (row 849, musl v1.1.2) by a token rename
(every generated declaration carries `M2`; the external names are M2's: DNV.M2.FatDnM2, DNV.M2.e_m2, DNV.M2.eDnM2_eq) and two
hand edits, both forced by M2's L2 claim, which is not v1.1.2's shape:

THE CLAIM. v1.1.2's `DnClaim` is a `Triple` whose post holds `DNS.dnSpec …` (a total function). M2's spec `DNS.dnSpecM2` is
FUEL-INDEXED and returns an Option, so its claim `DNV.M2.DnClaimM2H` takes a fuel `n`, a result `r` and the hypothesis
`DNS.dnSpecM2 … n = some r`, and is a `TripleH` (Brownfield/TripleH.lean: `Triple ∧ halting`). The bridge `dnM2_claim_x` is
DnClaimM2H at explicit binders, its `.1` (the partial `Triple`, the half S1's converse consumes). `dnM2_value_typed` is the
transfer at any fuel; `dnM2_value_typed_total` is the TOTAL corollary from `DNV.M2.dnM2_total : DnTotalM2H`, at DnTotalM2H's own
fuel expression (read from its text, never typed).
THE REDS. (1) and (2) are v1.1.2's (dest claimed to keep its OLD contents; the link with base and dest swapped); (3) is new: the
link claimed to musl v1.1.2's term (`DNJ.e_v2`, whose `DNV.eDn_eq` M2's import chain already holds) in place of M2's, so the
link is shown to name M2's program. The probe is not regenerated: ConstIrr's red-first ran at row 849 (bf-963).

From mk_dn_s12.py, unchanged: PLAIN PARAMETERS. T's ONE-REGION rule passes the offsets `end` and `src` as integer constants
INSIDE the initial tuple, so `eTyDnM2` is T's entry with its `ofInt` letOp annotated and the app into the dispatcher replaced by
`.app dnM2Fix (dnM2State en src)`; `dnM2Core` is its CLOSED twin `.app dnM2Fix (dnM2State 0 0)`. Then:
- every fact about `dnM2Core` is decided by the KERNEL (`decide +kernel`): the checker, wfB, fnOk, ok2, the table bound;
- the `ofInt` parameter comes off by S2B/LowerRetype's peel; the PLAIN ones by S2B/ConstIrr's constant-irrelevance family,
  through `dnM2State_zero : zeroInts (dnM2State en src) = dnM2State 0 0` (rfl);
- every link to the L2 term by erasure and the stepper's normaliser, as row 801's. Env: EnvCv's generic `envRel_cap2`.
Writes, under DIR (default: this tree; files opened 'x', never overwritten):
  Brownfield/S2B/TypedDnM2.lean     stage 1: the typed term, its core's kernel facts, the derivation, the controls
  Brownfield/S2B/StaticsDnM2.lean   stage 2: ok2, the table bound, Good, the closed instance's normal form, the link to DNR.eD
  Brownfield/S2B/EnvDnM2.lean       stage 2: the noovf instance (envRel_cap2)
  Brownfield/S2B/TransferDnM2.lean  stage 2: the bridge, the link, the fragment facts, DnClaimM2H onto the TYPED instance
                                    (value AND store), at any fuel and TOTAL
  attempts/S12DnM2Reds.lean         THREE reds: dest claimed to keep its OLD contents gd; the link with base and dest swapped;
                                    the link claimed to musl v1.1.2's term
READ, never typed: Γ₀ from the CAP-VAR header; the parameters, which are `ofInt`-wrapped (and their widths) and which are PLAIN,
from the entry; DnClaimM2H's binders, hypotheses (the spec hypothesis named `hSpec`), precondition, instance and post;
DnTotalM2H's fuel, checked against DnClaimM2H line by line; PostDn's body, with `o` replaced by the claim's result; the result
width from PostDn's value, cross-checked against sDn's retval slot; the opened DNV names, as the set of DNV definitions the
generated statements use. Refuses (rc 2) on any shape it does not expect.

usage: python3 -I tools/mk_dn_m2_s12.py [--outdir DIR]
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TL = 'Brownfield/TL_dn_expand_m2_mcvj.lean'
ENTRY = 'dn_expand_m2_mcvj'
GJ = 'Brownfield/GreenDnJ.lean'
G2 = 'Brownfield/GreenDnM2H2.lean'


def refuse(msg):
    print('mk_dn_m2_s12: REFUSED, ' + msg, file=sys.stderr)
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

    # ---- DnClaimM2H's text (GreenDnM2H2.lean): the claim at a fuel n, with result r, a TripleH
    gj = rd(GJ).split('\n')
    g2 = rd(G2).split('\n')
    i = [k for k, l in enumerate(g2) if l == 'def DnClaimM2H : Prop :=']
    if len(i) != 1:
        refuse('def DnClaimM2H : Prop := found %d times' % len(i))
    i = i[0]
    bm = re.match(r'^  ∀ (.*),$', g2[i + 1])
    if not bm:
        refuse('DnClaimM2H\'s binder line not in the expected shape')
    binders = bm.group(1)
    bgroups = balanced_groups(binders)
    bnames, int_groups, typed_b = [], [], []
    for g in bgroups:
        gm = re.match(r'\(([\w ]+) : (.+)\)$', g)
        if not gm:
            refuse('a binder group does not parse: %r' % g)
        names = gm.group(1).split()
        bnames += names
        typed_b += [(nm, gm.group(2)) for nm in names]
        if gm.group(2) == 'Int':
            int_groups.append(names)
    if len(int_groups) != 2 or sorted(int_groups[0]) != sorted(gamma) or len(int_groups[1]) != len(params):
        refuse('DnClaimM2H\'s Int binders %s are not the caps then the parameters' % int_groups)
    caps_claim, pnames = int_groups[0], int_groups[1]
    pmap = dict(zip(params, pnames))
    other_groups = [g for g in bgroups if not g.endswith(': Int)')]
    # the fuel and the result: the binders typed Nat and `Int × List Int` that come after the parameters
    fuel_b = [nm for nm, ty in typed_b if ty == 'Nat' and nm not in ('Lb', 'Ld')]
    res_b = [nm for nm, ty in typed_b if ty == 'Int × List Int']
    if len(fuel_b) != 1 or len(res_b) != 1 or bnames[-2:] != fuel_b + res_b:
        refuse('DnClaimM2H\'s last two binders are not one fuel (Nat) and one result (Int × List Int): %s' % typed_b)
    fuel_n, rname = fuel_b[0], res_b[0]
    # hypotheses: every line `    … →` up to the TripleH line, each split on ' → '
    hyps, k = [], i + 2
    while True:
        hm = re.match(r'^    (.*) →$', g2[k])
        if not hm:
            break
        hyps += [h.strip() for h in hm.group(1).split(' → ')]
        k += 1
    spec_h = [h for h in hyps if h.split()[0].startswith('DNS.')]
    if len(spec_h) != 1 or not spec_h[0].endswith(' %s = some %s' % (fuel_n, rname)):
        refuse('DnClaimM2H has not exactly one spec hypothesis `DNS.… %s = some %s`: %s' % (fuel_n, rname, spec_h))
    spec_c = spec_h[0]
    hnames = ['hSpec' if h == spec_c else 'h' + h.split()[0] for h in hyps]
    if len(set(hnames)) != len(hnames) or any('.' in n for n in hnames):
        refuse('hypothesis names %s are repeated or not identifiers' % hnames)
    tm = re.match(r'^    TripleH (\(.*\)) \(DNR\.eD \(e_m2 (.*)\) (\w+) (\w+)\)$', g2[k])
    if not tm:
        refuse('DnClaimM2H\'s TripleH line not in the expected shape')
    pre, inst_p, inst_b, inst_d = tm.group(1), tm.group(2).split(), tm.group(3), tm.group(4)
    if inst_p != pnames or [inst_b, inst_d] != caps_claim:
        refuse('DnClaimM2H\'s instance is not eD (e_m2 params) caps')
    inst = '(DNR.eD (DNV.M2.e_m2 %s) %s %s)' % (' '.join(inst_p), inst_b, inst_d)
    pm = re.match(r'^      \(PostDn (.*)\)$', g2[k + 1])
    if not pm or g2[k + 2].strip() != '':
        refuse('DnClaimM2H\'s post line not in the expected shape (or the statement does not end there)')
    post_toks = pm.group(1).split()
    post_head, o_text = post_toks[:-1], post_toks[-1]
    if o_text != rname:
        refuse('PostDn\'s last argument %r is not the claim\'s result %r' % (o_text, rname))
    claim_lines = g2[i + 1:k + 2]
    # ---- DnTotalM2H's text: the same statement without (n) (r) and the spec hypothesis, ∃ r at its own fuel
    it = [k2 for k2, l in enumerate(g2) if l == 'def DnTotalM2H : Prop :=']
    if len(it) != 1:
        refuse('def DnTotalM2H : Prop := found %d times' % len(it))
    it = it[0]
    binders_t = ' '.join(g for g in bgroups if g not in ('(%s : Nat)' % fuel_n, '(%s : Int × List Int)' % rname))
    if g2[it + 1] != '  ∀ %s,' % binders_t:
        refuse('DnTotalM2H\'s binders are not DnClaimM2H\'s without the fuel and the result: %r' % g2[it + 1])
    hyps_t = [h for h in hyps if h != spec_c]
    if g2[it + 2] != '    %s →' % ' → '.join(hyps_t):
        refuse('DnTotalM2H\'s hypotheses are not DnClaimM2H\'s without the spec: %r' % g2[it + 2])
    spec_pre = spec_c[:-len(' %s = some %s' % (fuel_n, rname))]
    em = re.match(r'^    ∃ %s, %s (.*) = some %s ∧$' % (re.escape(rname), re.escape(spec_pre), re.escape(rname)), g2[it + 3])
    if not em:
        refuse('DnTotalM2H\'s ∃ line is not `∃ r, <the claim\'s spec at a fuel> = some r ∧`: %r' % g2[it + 3])
    fuel_t = em.group(1)
    if balanced_groups(fuel_t) != [fuel_t]:
        refuse('DnTotalM2H\'s fuel is not one group: %r' % fuel_t)
    if g2[it + 4] != '  ' + g2[k] or g2[it + 5] != '  ' + g2[k + 1] or g2[it + 6].strip() != '':
        refuse('DnTotalM2H\'s TripleH and post lines are not DnClaimM2H\'s (indented by two)')
    spec_t = '%s %s' % (spec_pre, fuel_t)
    # ---- PostDn's body, o replaced by the claim's result
    j = [k2 for k2, l in enumerate(gj) if l.startswith('def PostDn (')]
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
    print('DnClaimM2H: binders %s; hypotheses %s (named %s); fuel %s, result %s; result bits %s'
          % (bnames, hyps, hnames, fuel_n, rname, rw))
    print('DnTotalM2H: the same statement at fuel %s (checked line by line)' % fuel_t)

    # ---- the DNV names the generated statements use (opened selectively, never the namespace)
    dnv_defs = set(re.findall(r'^(?:def|abbrev) (\w+)', '\n'.join(gj), re.M))
    used = ' '.join(hyps + [pre, regions, v0, 'PostDn'])
    opens = sorted(n for n in dnv_defs if tok(n).search(used))
    if 'PostDn' not in opens:
        refuse('PostDn not among the opened names')
    print('opened from Brownfield.DNV:', opens)

    g2t = '\n'.join(g2)
    if not re.search(r'^theorem eDnM2_eq \(base dest en src space : Int\) : DNR\.eD \(e_m2 en src space\) base dest =$', g2t, re.M):
        refuse('GreenDnM2H2\'s eDnM2_eq not in the expected shape')
    if not re.search(r'^theorem dnM2_claim : DnClaimM2H := by$', g2t, re.M):
        refuse('GreenDnM2H2\'s dnM2_claim not found')
    if not re.search(r'^theorem dnM2_total : DnTotalM2H := by$', g2t, re.M):
        refuse('GreenDnM2H2\'s dnM2_total not found')
    # red 3's object: v1.1.2's link equation, which M2's import chain (GreenDnM2H → GreenDn1H → GreenDnJH4 → GreenDnJ4) holds
    if not re.search(r'^theorem eDn_eq \(base dest en src space : Int\) : DNR\.eD \(DNJ\.e_v2 en src space\) base dest =$',
                     rd('Brownfield/GreenDnJ4.lean'), re.M):
        refuse('GreenDnJ4\'s eDn_eq (red 3\'s object) not in the expected shape')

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
    eTy_text = pre_o + '(.app dnM2Fix (dnM2State %s))' % PL + post_o
    inst_text = pre_c + '(.app dnM2Fix ' + state_c + ')' + post_c
    print('eTyDnM2: %d letOp annotation(s); the core cut out of the open entry (state %d characters) and the closed one (%d)'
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
        'prov': 'STATUS-vir row 873 stage S12 (PREDICTIONS-DN-M2-S12; GENERATED by tools/mk_dn_m2_s12.py, do not edit)',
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
        'swapped': '(DNR.eD (DNV.M2.e_m2 %s) %s %s)' % (' '.join(pnames), inst_d, inst_b),
        'v112': '(DNR.eD (DNJ.e_v2 %s) %s %s)' % (' '.join(pnames), inst_b, inst_d),
        # the TOTAL corollary: DnTotalM2H's binders and hypotheses, its fuel in the value theorem's fuel slot
        'rname': rname, 'spec_t': spec_t,
        'other_groups_t': ' '.join(g for g in other_groups
                                   if g not in ('(%s : Nat)' % fuel_n, '(%s : Int × List Int)' % rname)),
        'hyps_named_t': ' '.join('(%s : %s)' % (n, h) for n, h in zip(hnames, hyps) if h != spec_c),
        'bnames_t': ' '.join(b for b in bnames if b not in (fuel_n, rname)),
        'hnames_t': ' '.join(n for n, h in zip(hnames, hyps) if h != spec_c),
        'other_args_fuel': ' '.join(fuel_t if b == fuel_n else b for b in bnames
                                    if b not in caps_claim + pnames),
    }
    if len(gamma) != 2 or nb != 1 or len(plain_n) != 2:
        refuse('this generator is written for two caps, one ofInt parameter and two plain ones (found %d, %d, %d)'
               % (len(gamma), nb, len(plain_n)))

    core_defs = '''/-- Γ₀ (T's `--cap-var` header): `[%(hdr_c)s]`, %(ng)d caps. -/
def ΓdnM2 : Ctx S₂ := %(tcaps)s

/-- The term's own argument tuple at the plain parameters 0: the atom the fix is applied to, under the `ofInt` bind. -/
def dnM2Arg : Atom₂ :=
  match DNV.M2.e_m2 %(zeros)s with
  | %(nest_app)s => x
  | _ => .const .unit

/-- Γ₀ under the `ofInt` bind (index 0 first). -/
def ΓdnM2_1 : Ctx S₂ := %(binds)s :: ΓdnM2

/-- The fix's argument type, `inferA` of that tuple (an integer constant's type does not depend on its value), and its result
  type `bits %(rw)s` (the default block returns retval). -/
def dnM2Ta : Ty₂ := (inferA ΓdnM2_1 dnM2Arg).getD tunit
def dnM2Tr : Ty₂ := .base (.bits .w%(rw)s)

/-- T's dispatcher re-annotated (the fix's argument and result types, each binder by `retypeA`). Closed. -/
def dnM2Fix : Atom₂ := retypeA (dnM2Ta, dnM2Tr) ΓdnM2_1 DNV.M2.FatDnM2

/-- T's initial tuple (tools/splice_entry.py's output, never typed): the PLAIN parameters %(plain_txt)s are integer constants in it. -/
def dnM2State (%(PL)s : Int) : Atom₂ := %(state_o)s

/-- The closed twin: every plain parameter's constant zeroed. -/
theorem dnM2State_zero (%(PL)s : Int) : zeroInts (dnM2State %(PL)s) = dnM2State %(ZL)s := rfl

/-- The closed core: the app into the typed dispatcher at the twin. -/
def dnM2Core : Tm₂ := .app dnM2Fix (dnM2State %(ZL)s)
''' % d
    d['core_defs'] = core_defs

    typed = '''/-
  %(prov)s: stage 1 for
  the agent-written musl fix M2's __dn_expand over its hardened term (TL_dn_expand_m2_mcvj.lean), by row 801's SPLIT DESIGN with PLAIN
  parameters. `eTyDnM2` is T's entry with its `ofInt` letOp annotated by its width and the app into the dispatcher replaced by
  `.app dnM2Fix (dnM2State %(PL)s)`; T's ONE-REGION offsets %(plain_txt)s are integer constants INSIDE that tuple, so the core is not
  closed. `dnM2Core` is its closed twin (`dnM2State %(ZL)s`), whose facts the KERNEL decides (`decide +kernel`); the `ofInt` parameter
  comes off by S2B/LowerRetype's peel and the plain ones by S2B/ConstIrr's constant-irrelevance family. TWO caps
  (Γ₀ = [%(hdr_c)s]), one `ofInt` bind (%(widths_txt)s), a `bits %(rw)s` result. TypedS's store-capable checker,
  reused unchanged. ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.TypedS
import Brownfield.S2B.LowerRetype
import Brownfield.S2B.ConstIrr
import Brownfield.GreenDnM2H

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT retypeA)
open Brownfield.S2BL

%(core_defs)s
/-- The typed lift: T's entry (tools/splice_entry.py's output) with its letOp annotated by its width and the app into the
  dispatcher at the PLAIN parameters. -/
def eTyDnM2 (%(P)s : Int) : Tm₂ :=
  %(eTy_text)s

theorem FatDnM2_lower : lowerA DNV.M2.FatDnM2 = .code true %(entry)s_body := by
  unfold DNV.M2.FatDnM2 DNV.M2.DlDnM2; simp only [lowerA, lowerT_raiseT]

theorem dnM2Fix_lower : lowerA dnM2Fix = lowerA DNV.M2.FatDnM2 := by
  unfold dnM2Fix; exact lowerA_retypeA _ _ _

/-- The typed lift still lands on T's term: its erasure is T's entry, by the erasure lemmas (no evaluation of the body). -/
theorem lift_tyDnM2 (%(P)s : Int) : lowerT (eTyDnM2 %(P)s) = %(entry)s %(P)s := by
  unfold eTyDnM2 dnM2State %(entry)s
  simp only [lowerT, lowerL, lowerA, dnM2Fix_lower, FatDnM2_lower]

set_option maxRecDepth 200000 in
/-- The core's derivation, decided by the kernel. -/
theorem dnM2Core_check : checkT ΓdnM2_1 %(maskC)s dnM2Core dnM2Tr = true := by decide +kernel

/-- The checker accepts the typed lift for every value of the parameters (the peel, the family, then the core). -/
theorem dnM2_check (%(P)s : Int) : checkT ΓdnM2 %(maskT)s (eTyDnM2 %(P)s) dnM2Tr = true := by
  unfold eTyDnM2
  rw [%(peels_check)s, checkT_app_irr (dnM2State_zero %(PL)s)]
  exact dnM2Core_check

/-- The derivation, for every value of the parameters. -/
theorem dnM2_typedB (%(P)s : Int) : HasTypeB ΓdnM2 %(maskT)s (eTyDnM2 %(P)s) dnM2Tr :=
  checkT_sound _ _ _ _ (dnM2_check %(P)s)

set_option maxRecDepth 200000 in
/-- Control (a): the `tunit`-annotated lift fails the checker. -/
theorem ctlDnM2_untyped : checkT ΓdnM2 %(maskT)s (DNV.M2.e_m2 %(zeros)s) dnM2Tr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (b): the result type is constrained: D6's `prod tbool tint` is refused. -/
theorem ctlDnM2_pair : checkT ΓdnM2 %(maskT)s (eTyDnM2 %(zeros)s) (.prod tbool tint) = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (c): crc32's checker, which refuses every store, REFUSES this term, so the store clause is load-bearing here. -/
theorem ctlDnM2_nostore : S2BT.checkT ΓdnM2 %(maskT)s (eTyDnM2 %(zeros)s) dnM2Tr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownDnM2_untracked : checkT ΓdnM2 %(maskF)s (eTyDnM2 %(zeros)s) dnM2Tr = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnM2Core_wfB : Tm.wfB %(nbg)d dnM2Core = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnM2Core_fnOk : Tm.fnOk dnM2Core = true := by decide +kernel

/-- C2's statics on the typed term (the peel, the family, then the core). -/
theorem dnM2_wfB (%(P)s : Int) : Tm.wfB %(ng)d (eTyDnM2 %(P)s) = true := by
  unfold eTyDnM2
  rw [%(peels_wfB)s, wfB_app_irr (dnM2State_zero %(PL)s)]
  exact dnM2Core_wfB

theorem dnM2_fnOk (%(P)s : Int) : Tm.fnOk (eTyDnM2 %(P)s) = true := by
  unfold eTyDnM2
  rw [%(peels_fnOk)s, fnOk_app_irr (dnM2State_zero %(PL)s)]
  exact dnM2Core_fnOk

end Brownfield.S2BS

#print axioms Brownfield.S2BS.dnM2State_zero
#print axioms Brownfield.S2BS.lift_tyDnM2
#print axioms Brownfield.S2BS.dnM2Core_check
#print axioms Brownfield.S2BS.dnM2_check
#print axioms Brownfield.S2BS.dnM2_typedB
#print axioms Brownfield.S2BS.ctlDnM2_untyped
#print axioms Brownfield.S2BS.ctlDnM2_pair
#print axioms Brownfield.S2BS.ctlDnM2_nostore
#print axioms Brownfield.S2BS.ownDnM2_untracked
#print axioms Brownfield.S2BS.dnM2_wfB
#print axioms Brownfield.S2BS.dnM2_fnOk
''' % dict(d, entry=ENTRY)

    statics = '''/-
  %(prov)s: stage 2's
  static premises of S2B's `compile_refines_noovf` for M2's typed term `eTyDnM2` (TypedDnM2), and its link to the term the L2
  proofs are about (`DNR.eD (DNV.M2.e_m2 …)`, GreenDnM2H2's `eDnM2_eq`). The core's facts by the kernel; the `ofInt` parameter by its
  peel; the PLAIN parameters by S2B/ConstIrr's family, whose range test becomes their `inRange` hypotheses; the closed instance
  in normal form by the stepper's normaliser with `dnM2Fix_subst`; the link by erasure.
-/
import Brownfield.S2B.TypedDnM2
import Brownfield.S2B.ComposeT
import Brownfield.GreenDnM2H2
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BL

set_option maxRecDepth 200000 in
theorem dnM2Core_ok2 : Tm.ok2 dnM2Core = true := by decide +kernel

/-- The range test of the plain parameters, read off the tuple (every other integer constant in it is 0). -/
theorem intsInRange_dnM2State (%(PL)s : Int) : intsInRange (dnM2State %(PL)s) = (%(inr_plain)s) := by
  have h0 : inRange 0 = true := by decide
  simp only [dnM2State, intsInRange, h0, Bool.true_and, Bool.and_true]

/-- S2's constant-range test holds when every parameter is in range (the peel, the family's range test, then the core). -/
theorem dnM2_ok2 (%(P)s : Int) %(hin)s : Tm.ok2 (eTyDnM2 %(P)s) = true := by
  unfold eTyDnM2
  rw [%(peels_ok2)s, ok2_app_irr (dnM2State_zero %(PL)s), intsInRange_dnM2State,
    show Tm.ok2 (.app dnM2Fix (dnM2State %(ZL)s)) = true from dnM2Core_ok2]
  simp only [%(hin_commas)s, Bool.and_true, Bool.true_and]

set_option maxRecDepth 200000 in
/-- Control: the `ofInt` parameter (%(wrapped_first)s) out of range fails it. -/
theorem ctlDnM2_ok2_big : Tm.ok2 (eTyDnM2 %(big_wrapped)s) = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control: a PLAIN parameter (%(plain_first)s) out of range fails it too: the family's range test is the compiler's. -/
theorem ctlDnM2_ok2_bigPlain : Tm.ok2 (eTyDnM2 %(big_plain)s) = false := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnM2Core_hT : (lower2T ΓdnM2_1 dnM2Core []).2.length < 2 ^ 64 := by decide +kernel

/-- The table is in bound for every value of the parameters (the peel, the family, then the core). -/
theorem dnM2_hT (%(P)s : Int) : (lower2T ΓdnM2 (eTyDnM2 %(P)s) []).2.length < 2 ^ 64 := by
  unfold eTyDnM2
  rw [%(peels_hT)s, lower2T_app_irr_snd (dnM2State_zero %(PL)s)]
  exact dnM2Core_hT

/-- The caps are good values, one per Γ₀ slot, in Γ₀'s order. -/
theorem dnM2_good (%(C)s : Int) : Good %(capsL)s := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with %(good_cases)s <;> exact ⟨rfl, rfl, rfl⟩

theorem dnM2_hlen (%(C)s : Int) : (%(capsL)s : List Atom₂).length = ΓdnM2.length := rfl

set_option maxRecDepth 200000 in
theorem dnM2Fix_wfB0 : Atom.wfB 0 dnM2Fix = true := by decide +kernel

theorem dnM2Fix_subst (k : Nat) (v : Atom₂) : Atom.subst dnM2Fix k v = dnM2Fix :=
  Atom.subst_wfB dnM2Fix v (n := 0) dnM2Fix_wfB0 (Nat.zero_le k)

/-- The closed instance S2B compiles, in normal form (the right-hand side is tools/splice_entry_cv.py's output, annotated as
  eTyDnM2, spliced by tools/mk_dn_s12.py, never typed). -/
theorem dnM2_inst_eq (%(A)s : Int) : instL 0 %(capsL)s (eTyDnM2 %(P)s) =
    %(inst_text)s := by
  simp only [instL]; unfold eTyDnM2 dnM2State; vnorm dnM2Fix_subst

theorem dnM2Fix_round : raiseA (lowerA dnM2Fix) = DNV.M2.FatDnM2 := by
  rw [dnM2Fix_lower, FatDnM2_lower]; rfl

/-- S2B's source instance and the L2 proofs' `DNR.eD (DNV.M2.e_m2 …)` differ only in annotations (erasure; no evaluation of the
  body). -/
theorem dnM2_link (%(A)s : Int) :
    raiseT (lowerT (instL 0 %(capsL)s (eTyDnM2 %(P)s))) = %(inst)s := by
  rw [dnM2_inst_eq, DNV.M2.eDnM2_eq]
  simp only [lowerT, lowerL, lowerA, raiseT, raiseL, raiseA, dnM2Fix_round]

end Brownfield.S2BS

#print axioms Brownfield.S2BS.dnM2Core_ok2
#print axioms Brownfield.S2BS.intsInRange_dnM2State
#print axioms Brownfield.S2BS.dnM2_ok2
#print axioms Brownfield.S2BS.ctlDnM2_ok2_big
#print axioms Brownfield.S2BS.ctlDnM2_ok2_bigPlain
#print axioms Brownfield.S2BS.dnM2_hT
#print axioms Brownfield.S2BS.dnM2_good
#print axioms Brownfield.S2BS.dnM2_hlen
#print axioms Brownfield.S2BS.dnM2_inst_eq
#print axioms Brownfield.S2BS.dnM2_link
''' % d

    env = '''/-
  %(prov)s: three of S2B
  `compile_refines_noovf`'s four semantic premises for M2's typed instance, as EnvWj. `EnvRel` is TWO `VRel.cap`s, by EnvCv's
  generic `envRel_cap2`, in Γ₀'s order; `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a
  hypothesis here (stage 3). Every parameter's `inRange` is a hypothesis: the `ofInt` one by its peel, the PLAIN ones by
  S2B/ConstIrr's range test.
-/
import Brownfield.S2B.EnvCv
import Brownfield.S2B.StaticsDnM2

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **dnM2_compile_noovf.** M2's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every returning
    ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at `bits %(rw)s`. The
    type and static premises are stages 1–2's; `EnvRel` is `envRel_cap2` (Γ₀'s order); `Layout`/`MemRel` are `loader_ok`'s.
    Open: `hsrc`. -/
theorem dnM2_compile_noovf (%(A)s : Int) (%(lens)s : Nat) (σ : Store) %(hin)s
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) %(lookups)s
    (hsrc : SrcInRange (instL 0 %(capsL)s (eTyDnM2 %(P)s), σ)) :
    ∀ a σ' w, Steps₂ (instL 0 %(capsL)s (eTyDnM2 %(P)s), σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T ΓdnM2 (eTyDnM2 %(P)s) []).2 n
          (.run (lower2T ΓdnM2 (eTyDnM2 %(P)s) []).1 [%(run_args)s] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T ΓdnM2 (eTyDnM2 %(P)s) []).2 scaleLay σ' dnM2Tr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf ΓdnM2 %(maskT)s (eTyDnM2 %(P)s) dnM2Tr %(capsL)s _
    (dnM2_typedB %(P)s) (dnM2_wfB %(P)s) (dnM2_fnOk %(P)s) (dnM2_ok2 %(P)s %(hin_names)s) (dnM2_hlen %(C)s) (dnM2_good %(C)s)
    (dnM2_hT %(P)s) (envRel_cap2 %(env_h)s) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.dnM2_compile_noovf
''' % d

    transfer_thm = '''/-- Every ⟶₂ run of S2B's typed instance that returns, returns M2's result value `%(rname)s.1` as `bits %(rw)s`, and leaves the two
  regions as DnClaimM2H's post states them (base unchanged, dest holding the result's cells over its old contents), at every fuel at
  which M2's spec returns `%(rname)s`. DnClaimM2H's hypotheses, named. Partial correctness only. ASSUMED (B1): end and src are offsets
  into base's region within its length. -/
theorem dnM2_value_typed (%(A)s : Int) %(other_groups)s
    %(hyps_named)s
    (σ σf : Store) (hP : %(pre)s σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 %(capsL)s (eTyDnM2 %(P)s), σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (%(v0)s : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        %(regions)s σq := by
  obtain ⟨kI, hI⟩ := (s1_refines _ (dnM2_frag_typed %(A)s) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [dnM2_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (dnM2_frag_eD %(A)s) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := dnM2_claim_x %(bnames)s %(hnames)s σ σf hP hd hwf
  obtain ⟨v, σq, hv', hq, hσ, -, hQ⟩ := hpost a' σ' hs'
  obtain ⟨hvR, hR⟩ := hQ
  subst hvR
  rw [hw'] at hv'
  cases hv'
  exact ⟨hv.symm, σq, hq, hσ, hR⟩
''' % d
    d['transfer_thm'] = transfer_thm
    # a proof-local name equal to a claim binder would capture it (M2's fuel `n` met v1.1.2's `obtain ⟨n, hI⟩`): refuse
    locals_ = set(re.findall(r"obtain ⟨([^⟩]*)⟩", transfer_thm))
    locals_ = {x.strip() for grp in locals_ for x in grp.split(',')} - {'-'}
    clash = sorted(locals_ & set(bnames + hnames))
    if clash:
        refuse('the transfer proof binds %s, which the claim\'s binders or hypotheses also name' % clash)
    total_thm ='''/-- TOTAL (from `DNV.M2.dnM2_total : DnTotalM2H`): on DnClaimM2H's hypotheses without the spec's, M2's spec RETURNS some
  `%(rname)s` at DnTotalM2H's own fuel, and every ⟶₂ run of S2B's typed instance that returns, returns `%(rname)s.1` as `bits %(rw)s` and
  leaves the two regions as the post states them. Partial correctness of the TYPED instance (that it halts is TripleH's second
  half, on the L2 term, and is not carried here). -/
theorem dnM2_value_typed_total (%(A)s : Int) %(other_groups_t)s
    %(hyps_named_t)s :
    ∃ %(rname)s, %(spec_t)s = some %(rname)s ∧
      ∀ (σ σf : Store), %(pre)s σ → Store.Disj σ σf → Store.WF (σ ⊎ σf) →
        ∀ (a w : Atom₂) (σ' : Store), Steps₂ (instL 0 %(capsL)s (eTyDnM2 %(P)s), σ ⊎ σf) (.ret a, σ') →
          Atom.eval a = some w →
          valOf w = valOf (%(v0)s : Atom₂) ∧
            ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
              %(regions)s σq := by
  obtain ⟨%(rname)s, hSpec, -⟩ := DNV.M2.dnM2_total %(bnames_t)s %(hnames_t)s
  exact ⟨%(rname)s, hSpec, fun σ σf hP hd hwf a w σ' hs hw =>
    dnM2_value_typed %(A)s %(other_args_fuel)s %(hnames)s σ σf hP hd hwf a w σ' hs hw⟩
''' % d
    d['total_thm'] = total_thm
    transfer = '''/-
  %(prov)s: stage 2, M2's
  L2 claim (`DNV.M2.dnM2_claim : DnClaimM2H`, GreenDnM2H2) carried onto the TYPED instance that S2B's chain compiles, through S1,
  in TransferWj's form, the STORE included. DnClaimM2H is a `TripleH` at a fuel (M2's spec is fuel-indexed); `dnM2_claim_x`
  states it at explicit binders, generated from its own text, and keeps its `.1`, the partial `Triple`. `dnM2_value_typed_total`
  is the TOTAL corollary from `DNV.M2.dnM2_total`. No ⟶₂ lemma is new. Partial correctness only. The link and the two fragment
  facts by the split design (erasure, the normaliser, the kernel).
-/
import Brownfield.S2B.StaticsDnM2
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.DNV (%(opens)s)

/-- The bridge: DnClaimM2H at explicit binders (its text, generated), its partial half (TripleH's `.1`). -/
theorem dnM2_claim_x %(binders)s
    %(hyps_named)s :
    Triple %(pre)s %(inst)s
      %(post)s :=
  (DNV.M2.dnM2_claim %(bnames)s %(hnames)s).1

set_option maxRecDepth 200000 in
theorem dnM2Fix_wfB%(nb)d : Atom.wfB %(nb)d dnM2Fix = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem dnM2Fix_fnOk : Atom.fnOk dnM2Fix = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatDnM2_wfB%(nb)d : Atom.wfB %(nb)d DNV.M2.FatDnM2 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatDnM2_fnOk : Atom.fnOk DNV.M2.FatDnM2 = true := by decide +kernel

/-- The typed instance and DnClaimM2H's term have one IR program (erasure; no evaluation of the body). -/
theorem dnM2_lowerT_link (%(A)s : Int) :
    lowerT (instL 0 %(capsL)s (eTyDnM2 %(P)s)) = lowerT %(inst)s := by
  rw [dnM2_inst_eq, DNV.M2.eDnM2_eq]
  simp only [lowerT, lowerL, lowerA, dnM2Fix_lower]

theorem dnM2_frag_typed (%(A)s : Int) : Fragment.ok (instL 0 %(capsL)s (eTyDnM2 %(P)s)) = true := by
  rw [dnM2_inst_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, dnM2Fix_wfB%(nb)d, dnM2Fix_fnOk]
  rfl

theorem dnM2_frag_eD (%(A)s : Int) : Fragment.ok %(inst)s = true := by
  rw [DNV.M2.eDnM2_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, FatDnM2_wfB%(nb)d, FatDnM2_fnOk]
  rfl

%(transfer_thm)s
%(total_thm)s
end Brownfield.S2BS

#print axioms Brownfield.S2BS.dnM2_claim_x
#print axioms Brownfield.S2BS.dnM2_lowerT_link
#print axioms Brownfield.S2BS.dnM2_frag_typed
#print axioms Brownfield.S2BS.dnM2_frag_eD
#print axioms Brownfield.S2BS.dnM2_value_typed
#print axioms Brownfield.S2BS.dnM2_value_typed_total
''' % d

    # the three reds, each one asserted edit of a green theorem's text
    red1 = once(transfer_thm, regions, regions.replace(old_d.group(1), gd_name.group(1)), 'red 1 regions')
    red1 = once(red1, 'theorem dnM2_value_typed ', 'theorem dnM2_value_typed_oldD ', 'red 1 name')
    a0 = statics.index('/-- S2B\'s source instance and the L2 proofs\'')
    a1 = statics.index('\nend Brownfield.S2BS')
    link = statics[a0:a1]
    red2 = once(link, '= %s := by' % inst, '= %s := by' % d['swapped'], 'red 2 instance')
    red2 = once(red2, 'theorem dnM2_link ', 'theorem dnM2_link_capswap ', 'red 2 name')
    red3 = once(link, '= %s := by' % inst, '= %s := by' % d['v112'], 'red 3 instance')
    red3 = once(red3, 'rw [dnM2_inst_eq, DNV.M2.eDnM2_eq]', 'rw [dnM2_inst_eq, DNV.eDn_eq]', 'red 3 equation')
    red3 = once(red3, 'theorem dnM2_link ', 'theorem dnM2_link_v112 ', 'red 3 name')
    red = '''/-
  STATUS-vir row 873 stage S12 (PREDICTIONS-DN-M2-S12): the THREE REDS, GENERATED by tools/mk_dn_m2_s12.py. (1)
  dnM2_value_typed_oldD: dest's region claimed to hold its OLD contents, where the program writes the result's cells; expected ONE
  error, on its last `exact`. (2) dnM2_link_capswap: the link to DnClaimM2H's term with base and dest swapped in eD's arguments;
  expected ONE error, inside the theorem (the normaliser leaves the two cap slots unequal). (3) dnM2_link_v112: the link claimed to
  musl v1.1.2's term (`DNJ.e_v2`, rewritten by its own `DNV.eDn_eq`) in place of M2's; expected ONE error, inside the theorem
  (the two dispatchers and the two initial tuples are not equal).
-/
import Brownfield.S2B.TransferDnM2

namespace Brownfield.S2BS.RDM2
open VIRC VIRL1 VIRL2
open Brownfield.S2BL
open Brownfield.DNV (%(opens)s)

%%s
%%s
%%s
end Brownfield.S2BS.RDM2
''' % d % (red1, red2, red3)

    outs = [('Brownfield/S2B/TypedDnM2.lean', typed), ('Brownfield/S2B/StaticsDnM2.lean', statics),
            ('Brownfield/S2B/EnvDnM2.lean', env), ('Brownfield/S2B/TransferDnM2.lean', transfer),
            ('attempts/S12DnM2Reds.lean', red)]
    for rel, text in outs:
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'x', encoding='utf-8').write(text)
        lines = text.split('\n')
        marks = [(k + 1, l.strip()[:30]) for k, l in enumerate(lines)
                 if re.match(r'theorem (dnM2_value_typed_oldD|dnM2_link_capswap|dnM2_link_v112) ', l)
                 or l.strip().startswith('exact ⟨hv.symm') or l.startswith('end Brownfield.S2BS.')]
        print('%s: %d lines%s' % (rel, text.count('\n'), ('; marks %s' % marks) if rel.startswith('attempts') else ''))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
