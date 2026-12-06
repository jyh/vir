#!/usr/bin/env python3
"""mk_unesc_w_s1.py — STATUS-vir row 823 S1 (PREDICTIONS-UNESC-W-S1): the VALUE skeleton of sudo 1.9.5p2's set_cmnd W twin (the
fix) over its HARDENED term, in GreenCaresWholeJ's form (tools/mk_cares_whole_s1.py), GENERATED so nothing in it is typed:
- the term: T at mk_unesc_w_0a.py's FLAGS, refused unless T regenerates Brownfield/TL_unesc_w_fixed_mcvj.lean byte for byte;
- the chain: T's labels less the last (the default under --no-default) are the tested blocks; `splitN` takes twice their number;
- the default: tools/splice_default.py's text at the last tested tag, never typed;
- the state `sWv`: one binder per slot of info['layout'], its kind read from T's INITIAL tuple and refused unless it agrees with the
  slot's class; a name the layout uses twice gets its class as a suffix (retval's NULL flag, from's tag);
- the regions: NewArgv, call, s1, s2 (REGION_ORDER), checked against T's cap slots, call the heap cap (info['heapcap']);
- the smoke lemmas, each block's jumps and memory ops read from T and refused unless they are the shape the lemma assumes:
  v28 (the return), v26 (av's probe on NewArgv, region 1), v25 (to's probe and a store on call, region 2), v19a/v19b (from's probe
  through the TAG DISPATCH: s1, region 3, and s2, region 4);
- the RED file: v19a/v19b under StepW's `vrunVW` (the control), and under `vrunVW4` less ONE of StepW4's five stepping rules each
  (the mutants, each macro built by deleting one alternative from StepW4.lean's own `vstepVW4` text), beside green copies.
Under --in-tag the caller's pointer array holds TAGS, not addresses: the program is not byte-for-byte sudo's caller.
usage: python3 -I tools/mk_unesc_w_s1.py OUTDIR   (writes OUTDIR/GreenUnescWJ.lean and OUTDIR/GreenUnescWJRed.lean; either
       existing is refused)"""
import importlib.util
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
LL = 'object-SUDO/unescape_fixed_w.O0.ll'
LNAME = 'unesc_w_fixed_mcvj'
REGION_ORDER = ['NewArgv', 'call', 's1', 's2']   # checked below against T's caps and heap cap
KIND = {'slot': 'bits', 'off': 'int', 'cap': 'cap', 'nul': 'bool', 'tag': 'int'}
STEPW4 = 'Brownfield/S2B/StepW4.lean'


def load(name, path=None):
    spec = importlib.util.spec_from_file_location(name, path or os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def die(msg):
    sys.exit('REFUSED: ' + msg)


def main(argv):
    if len(argv) != 2:
        die('usage: mk_unesc_w_s1.py OUTDIR')
    outdir = argv[1]
    outs = [os.path.join(outdir, 'GreenUnescWJ.lean'), os.path.join(outdir, 'GreenUnescWJRed.lean')]
    for o in outs:
        if os.path.exists(o):
            die('%s exists' % o)
    T = load('llvm2s1')
    W0A = load('mk_unesc_w_0a')
    CP = load('cut_planner')
    CS1 = load('mk_cares_whole_s1')
    prog, info, _t = T.translate(open(os.path.join(ROOT, LL)).read(), **W0A.FLAGS)
    tl = os.path.join(ROOT, 'Brownfield', 'TL_%s.lean' % LNAME)
    if T.lean_file(prog, info, LNAME).encode('utf-8') != open(tl, 'rb').read():
        die('T does not regenerate %s' % tl)
    body = LNAME + '_body'
    labels = info['labels']
    tested = len(labels) - 1
    layout = info['layout']
    widths, comps = CS1.initial_tuple(prog)
    if comps[0] != ('int', 0) or len(comps) != len(layout) + 1:
        die('the entry state has %d components after the tag, the layout %d slots' % (len(comps) - 1, len(layout)))
    count = {}
    for _, s in layout:
        count[s] = count.get(s, 0) + 1
    slots = []                                    # (slot name, binder, kind, width)
    for (cls, sname), c in zip(layout, comps[1:]):
        k, w = CS1.kind_of(c, widths)
        if KIND.get(cls) != k:
            die('slot %s: T\'s layout says %s, its initial value is %s' % (sname, cls, k))
        b = 's_' + sname.replace('.', '_') + ('_' + cls if count[sname] > 1 and cls != 'off' else '')
        slots.append((sname, b, k, w))
    if len(set(b for _, b, _, _ in slots)) != len(slots):
        die('two slots share a binder')
    caps = [s for s, _, k, _ in slots if k == 'cap']
    heap = [h for h, _ in info.get('heapcap', [])]
    if sorted(caps) != sorted(REGION_ORDER) or heap != [REGION_ORDER[1]]:
        die('regions %s, heap cap %s: not REGION_ORDER %s with the heap second' % (caps, heap, REGION_ORDER))
    cmap = {}                                     # (T's slot class, slot name) -> binder
    for (cls, s), (_, b, _, _) in zip(layout, slots):
        if (cls, s) in cmap:
            die('slot (%s, %s) twice in the layout' % (cls, s))
        cmap[(cls, s)] = b
    try:
        b_ret, b_nul, b_tag = cmap[('off', 'retval')], cmap[('nul', 'retval')], cmap[('tag', 'from')]
        b_av, b_to, b_from = cmap[('off', 'av')], cmap[('off', 'to')], cmap[('off', 'from')]
    except KeyError as e:
        die('the layout has no slot %s' % (e,))
    sp = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'splice_default.py'), tl, body, str(tested - 1)],
                        capture_output=True, text=True)
    if sp.returncode:
        die('splice_default rc %d: %s' % (sp.returncode, sp.stderr))
    dret = sp.stdout.strip()

    # the smoke blocks, read from T (a load at offset -1 is the dispatch's fault arm, which a known tag never reaches)
    names = ['tag'] + [s for s, _, _, _ in slots]

    def slot_name(o):
        if isinstance(o, tuple) and o and o[0] == 'fst':
            k, e = 0, o[1]
            while isinstance(e, tuple) and e[0] == 'snd':
                k, e = k + 1, e[1]
            if e == ('var', 'x'):
                return names[k]
        return None

    def memops(o, env, out):
        if isinstance(o, tuple) and o:
            if o[0] == 'letE' and isinstance(o[1], tuple) and o[1][0] == 'ret':
                env = dict(env)
                env[o[2]] = slot_name(o[1][1])
                memops(o[3], env, out)
                return out
            if o[0] == 'letOp' and o[1] in ('load', 'store'):
                a, off = o[2][0], o[2][1]
                out.append((o[1], env.get(a[1]) if a[0] == 'var' else None, off == ('int', -1)))
                memops(o[4], env, out)
                return out
            for x in o:
                memops(x, env, out)
        elif isinstance(o, list):
            for x in o:
                memops(x, env, out)
        return out

    bl = {k: (lab, b) for k, lab, b in CP.blocks_of(prog, info, nodefault=True)}
    want = {26: ([11], [('load', 'NewArgv')]), 25: ([26], [('store', 'call'), ('load', 'call'), ('store', 'call')]),
            19: ([20], [('load', 's1'), ('load', 's2')])}
    for k, (js, ms) in want.items():
        lab, b = bl[k]
        gj = sorted(set(CS1.jumps(b, [])))
        gm = [(op, c) for op, c, probe in memops(b, {}, []) if not probe]
        if gj != js or gm != ms:
            die('b%d: jumps %s and memory %s, the lemma assumes %s and %s' % (k, gj, gm, js, ms))
    dflt = bl[tested][1] if tested in bl else None
    if not dret.startswith('(.ite (.fst') or '(.ret (.pair (.const (.bool false)) (.const (.int 0))))' not in dret:
        die('the default is not the nullable return: %s' % dret[:80])

    # StepW4's stepping alternatives, for the red file's mutants
    sw4 = open(os.path.join(ROOT, STEPW4), encoding='utf-8').read()
    m = re.search(r'macro "vstepVW4" : tactic => `\(tactic\| first\n(.*?)\)\n\nsyntax', sw4, re.S)
    if not m:
        die('StepW4.lean: the vstepVW4 macro not found')
    alts, cur = [], None
    for line in m.group(1).split('\n'):
        if line.startswith('  | '):
            cur = [line[4:]]
            alts.append(cur)
        elif cur is not None and line.startswith('      '):
            cur.append(line.strip())
        else:
            die('StepW4.lean: an unexpected line in vstepVW4: %r' % line)
    alts = [' '.join(a) for a in alts]
    if alts[0] != 'vstepVW' or len(alts) != 6:
        die('StepW4.lean: vstepVW4 is not vstepVW then five rules: %r' % alts)
    rule_of = {}
    for a in alts[1:]:
        r = re.search(r'Brownfield\.(\w+)', a)
        rule_of[r.group(1)] = a

    # ---- text
    def binders(sel):
        ty = {'bits': lambda w: 'BitVec %d' % w, 'int': lambda w: 'Int', 'cap': lambda w: 'Int', 'bool': lambda w: 'Bool'}
        return ' '.join('(%s : %s)' % (b, ty[k](w)) for s, b, k, w in slots if sel(s, k, b))

    def atom(b, k, w):
        return {'bits': '(.const (.bits .w%d %s))' % (w, b) if w else None, 'int': '(.const (.int %s))' % b,
                'cap': '(.const (.cap %s))' % b, 'bool': '(.const (.bool %s))' % b}[k]

    sw_text = '.pair (.const (.int n)) ' + ''.join('(.pair %s ' % atom(b, k, w) for s, b, k, w in slots) + \
        '(.const (.int 0))' + ')' * len(slots)
    nc = [(s, b, k, w) for s, b, k, w in slots if k != 'cap']

    def sw_args():
        return ' '.join(s if k == 'cap' else b for s, b, k, w in slots)

    def twv_args(over=None):
        over = over or {}
        return ' '.join(over.get(b, b) for s, b, k, w in nc)

    reg_b = ' '.join(REGION_ORDER)
    L = {'NewArgv': 'La', 'call': 'Lc', 's1': 'L1', 's2': 'L2'}
    pre = {'NewArgv': 'fa', 'call': 'gC', 's1': 'f1', 's2': 'f2'}
    post = dict(pre, call='hC')

    def chain(fs):
        return ' ∗ '.join('RegionAt %s %s %s' % (r, L[r], fs[r]) for r in REGION_ORDER)

    TW = 'TWv %s La Lc L1 L2 fa f1 f2' % reg_b
    flagtxt = W0A.ARGV
    nc_free = lambda drop: binders(lambda s, k, b: k != 'cap' and b not in drop)
    sec = '(%s : Int) (La Lc L1 L2 : Nat) (fa f1 f2 : Int → Int) (v0 : Atom₂) (hC : Int → Int)' % reg_b
    decl = '\n  DECLARED: under --in-tag the caller\'s pointer array holds TAGS (0 NULL, j the caller\'s string s_j), not addresses, so\n  the program is not byte-for-byte sudo\'s caller.'
    head = f'''/-
  STATUS-vir row 823 S1 (PREDICTIONS-UNESC-W-S1; GENERATED by tools/mk_unesc_w_s1.py, do not edit): the VALUE skeleton of sudo
  1.9.5p2's set_cmnd W twin (the fix) over its HARDENED term (TL_{LNAME}.lean, T: {flagtxt}), in GreenCaresWholeJ's form:
  the chain of {tested} tested blocks and the default (`splitN {2 * tested}`), the default spliced by tools/splice_default.py, the
  state `sWv` with one binder per slot of T's layout ({len(slots)} after the tag; kinds read from T's initial tuple), and FOUR
  regions, {', '.join(REGION_ORDER)} (NewArgv holds the TAGS; call is the heap region, heapcap's TRUSTED allocator contract),
  `∗` right-nested; NewArgv's, s1's and s2's contents the same before and after, call's gC before and hC after. The smoke lemmas:
  v28 (the return), v26 (av's probe: a load on NewArgv, region 1), v25 (to's probe and `*to = ' '`: region 2) and v19a/v19b
  (from's probe THROUGH THE TAG DISPATCH: tag 1 reads s1, region 3; tag 2 reads s2, region 4); all but v28 in CPS. The dispatch
  steps by Brownfield.S2B.StepW4's rules (`vrunVW4`).{decl}
-/
import Brownfield.UnescWWjProbe
import Brownfield.S2B.StepW4

namespace Brownfield.WV
open VIRC VIRL1 VIRL2
'''
    skel = f'''
def DlWv : Tm₂ := raiseT {body}
def FatWv : Atom₂ := .fix tunit tunit DlWv

/-- T's dispatcher for the W fixed twin is a `chain` of {tested} tested blocks and a default (kernel-checked, every tag). -/
theorem wv_chain : {body} =
    chain 0 (splitN {2 * tested} {body}).1 (splitN {2 * tested} {body}).2 := rfl
example : (splitN {2 * tested} {body}).1.length = {tested} := rfl

/-- The default (block {tested}, `return`): the nullable return on retval's NULL flag (spliced, never typed). -/
def dRetWv : Code := {dret}
theorem wv_default : (splitN {2 * tested} {body}).2 = dRetWv := rfl

theorem FatWv_subst (k : Nat) (v : Atom₂) : Atom.subst FatWv k v = FatWv :=
  Atom.subst_wfB FatWv v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, then one component per slot of T's layout ({', '.join(b[2:] for _, b, _, _ in slots)}). -/
def sWv (n : Nat) {binders(lambda s, k, b: True)} : Atom₂ :=
  {sw_text}

/-- The value post: the result is v0; NewArgv, s1 and s2 hold their contents; call holds hC. -/
def PostWv ({reg_b} : Int) (La Lc L1 L2 : Nat) (fa f1 f2 : Int → Int) (v0 : Atom₂) (hC : Int → Int) : Atom₂ → Assn :=
  fun v σ => v = v0 ∧ ({chain(post)}) σ

/-- The value triple from block n's entry, with call's contents gC. -/
def TWv ({reg_b} : Int) (La Lc L1 L2 : Nat) (fa f1 f2 : Int → Int) (v0 : Atom₂) (hC : Int → Int) (n : Nat)
    {nc_free(())}
    (gC : Int → Int) : Prop :=
  Triple ({chain(pre)}) (.app FatWv (sWv n {sw_args()}))
    (PostWv {reg_b} La Lc L1 L2 fa f1 f2 v0 hC)

theorem goWv {{P : Assn}} {{Q : Atom₂ → Assn}} {{a v : Atom₂}} {{c : Code}} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatWv)) = some (.const (.int t)))
    (hb : (splitN {2 * tested} {body}).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatWv) Q) : Triple P (.app FatWv a) Q :=
  enter t wv_chain ha hv hb h

theorem goRWv {{P : Assn}} {{Q : Atom₂ → Assn}} {{a v : Atom₂}} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatWv)) = some (.const (.int {tested})))
    (h : Triple P (((raiseT dRetWv).subst 0 v).subst 0 FatWv) Q) : Triple P (.app FatWv a) Q := by
  rw [← wv_default] at h
  exact enter_default {tested} wv_chain ha hv rfl h

theorem jWv {{P : Assn}} {{Q : Atom₂ → Assn}} {{a a' v : Atom₂}} (h : Triple P (.app FatWv a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatWv a) Q :=
  jump_congr h ha ha'
'''

    def tw(n, over=None, g='gC', v0='v0'):
        return '%s %s hC %d %s %s' % (TW, v0, n, twv_args(over), g)

    def smoke(nm, run, suffix=''):
        """The CPS smoke lemmas, under the stepping tactic `run`."""
        out = {}
        out['v26'] = f'''/-- Block 26 (`for.inc52`, `av++`): av's probe, a load on NewArgv (region 1), then block 11 with av + 1; in CPS. -/
theorem v26{suffix} {nc_free(())} (gC : Int → Int)
    (ha0 : 0 ≤ {b_av}) (haL : {b_av} < (La : Int))
    (H : {tw(11, {b_av: '(%s + 1)' % b_av})}) :
    {tw(26)} := by
  unfold TWv; refine goWv 26 rfl rfl rfl ?_; {run} FatWv_subst
  exact jWv H rfl rfl
'''
        out['v25'] = f'''/-- Block 25 (`if.end50`, `*to++ = ' '`): to's probe (a load on call) and the store of 32 at to (region 2), then block 26 with
  to + 1; in CPS. -/
theorem v25{suffix} {nc_free(())} (gC : Int → Int)
    (ht0 : 0 ≤ {b_to}) (htL : {b_to} < (Lc : Int))
    (H : ∀ gC' : Int → Int, {tw(26, {b_to: '(%s + 1)' % b_to}, "gC'")}) :
    {tw(25)} := by
  unfold TWv; refine goWv 25 rfl rfl rfl ?_; {run} FatWv_subst
  exact jWv (H _) rfl rfl
'''
        for t, rg, ln in (('a', 's1', 'L1'), ('b', 's2', 'L2')):
            j = '1' if t == 'a' else '2'
            out['v19' + t] = f'''/-- Block 19 (`if.then33`, `from++` past a backslash), from's tag {j}: from's probe THROUGH THE TAG DISPATCH, a load on {rg}
  (region {3 if t == 'a' else 4}), then block 20 with from + 1; in CPS. -/
theorem v19{t}{suffix} {nc_free((b_tag,))} (gC : Int → Int)
    (hf0 : 0 ≤ {b_from}) (hfL : {b_from} < ({ln} : Int))
    (H : {tw(20, {b_from: '(%s + 1)' % b_from, b_tag: j})}) :
    {tw(19, {b_tag: j})} := by
  unfold TWv; refine goWv 19 rfl rfl rfl ?_; {run} FatWv_subst
  exact jWv H rfl rfl
'''
        return out

    v28 = f'''/-- Block {tested} (return), retval's NULL flag false: `ret (true, retval)`, into PostWv, call holding the post's contents. -/
theorem v28 {nc_free((b_nul,))} :
    {tw(tested, {b_nul: 'false'}, 'hC', '(.pair (.const (.bool true)) (.const (.int %s)))' % b_ret)} := by
  unfold TWv; refine goRWv rfl rfl ?_; unfold dRetWv
  vrunVW4 FatWv_subst; exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)
'''
    sm = smoke('main', 'vrunVW4')
    main_txt = head + skel + '\nsection\nvariable ' + sec + '\n\n' + v28 + '\n' + '\n'.join(sm[k] for k in ('v26', 'v25', 'v19a', 'v19b')) + \
        '\nend\n\nend Brownfield.WV\n\n' + ''.join('#print axioms %s\n' % n for n in (
            'Brownfield.letIte_true_rule', 'Brownfield.letIte_false_rule', 'Brownfield.letLetRet_rule', 'Brownfield.ld3',
            'Brownfield.ld4', 'Brownfield.dispLd3', 'Brownfield.dispLd4', 'Brownfield.WV.wv_chain', 'Brownfield.WV.v28',
            'Brownfield.WV.v26', 'Brownfield.WV.v25', 'Brownfield.WV.v19a', 'Brownfield.WV.v19b'))

    # the red file: the control (vrunVW), one mutant per stepping rule, and the green copies
    mut = {'noLetIteT': ('letIte_true_rule', 'a'), 'noLetIteF': ('letIte_false_rule', 'b'),
           'noLetLet': ('letLetRet_rule', 'a'), 'noDisp3': ('dispLd3', 'a'), 'noDisp4': ('dispLd4', 'b')}
    if sorted(r for r, _ in mut.values()) != sorted(rule_of):
        die('the mutants %s do not cover StepW4\'s rules %s' % (sorted(r for r, _ in mut.values()), sorted(rule_of)))
    macros = ''
    for nm, (rule, _) in mut.items():
        rest = [a for a in alts if a != rule_of[rule]]
        macros += 'macro "vstepW_%s" : tactic => `(tactic| first\n%s)\n\nsyntax "vrunW_%s " ident : tactic\nmacro_rules\n  | `(tactic| vrunW_%s $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepW_%s; try vnorm $h))))\n\n' % (
            nm, '\n'.join('  | ' + a for a in rest), nm, nm, nm)
    red_parts = []
    for t in ('a', 'b'):
        red_parts.append(smoke('J', 'vrunVW', '_J')['v19' + t])
    for nm, (rule, t) in mut.items():
        red_parts.append(smoke(nm, 'vrunW_' + nm, '_' + nm)['v19' + t])
    for t in ('a', 'b'):
        red_parts.append(smoke('green', 'vrunVW4', '_green')['v19' + t])
    red_txt = f'''/-
  STATUS-vir row 823 S1 (PREDICTIONS-UNESC-W-S1; GENERATED by tools/mk_unesc_w_s1.py, do not edit): the RED file. v19a/v19b
  (from's probe through the tag dispatch, regions 3 and 4) restated under StepW's `vrunVW` (`_J`, the control: no dispatch
  rule), under `vrunVW4` less ONE of StepW4's five stepping rules each (each macro is StepW4's `vstepVW4` text with that one
  alternative deleted), and under `vrunVW4` itself (`_green`).{decl}
-/
import Brownfield.GreenUnescWJ

namespace Brownfield.WV
open VIRC VIRL1 VIRL2

{macros}section
variable {sec}

''' + '\n'.join(red_parts) + '\nend\n\nend Brownfield.WV\n'
    os.makedirs(outdir, exist_ok=True)
    for path, txt in zip(outs, (main_txt, red_txt)):
        with open(path, 'x', encoding='utf-8') as f:
            f.write(txt)
        print('wrote %s (%d B)' % (path, len(txt.encode('utf-8'))))
    print('chain %d tested, splitN %d; %d slots after the tag; regions %s; StepW4 rules %s' % (
        tested, 2 * tested, len(slots), REGION_ORDER, sorted(rule_of)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
