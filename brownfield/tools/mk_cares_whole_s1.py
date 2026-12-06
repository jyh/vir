#!/usr/bin/env python3
"""mk_cares_whole_s1.py — STATUS-vir row 792 S1 (PREDICTIONS-CARES-WHOLE-S1): the whole of c-ares ares_create_query's VALUE
skeleton over its HARDENED term, in GreenCaresFixedCvJ's form (lines 1–60) with TFjV's value triple, GENERATED so nothing in it
is typed:
- the term: cut_planner.EXTRA's `cares_whole_j`, refused unless T regenerates Brownfield/TL_cares_whole_mcvj.lean byte for byte;
- the chain: T's labels less the last (the default under --no-default) are the tested blocks; `splitN` takes twice their number;
- the default: tools/splice_default.py's text of the generated file at the last tested tag, never typed;
- the state `sW`: one binder per slot of info['layout'], its Lean kind read from T's own INITIAL tuple (the wrapper's letOp widths
  for a parameter, the constant's kind for every other slot) and refused unless it agrees with the layout's slot class;
- the regions: every cap slot of the layout, in the order name, the heap cap (info['heapcap']), then the out-cells (REGION_ORDER
  below, checked against T: the same set as the layout's caps, the heap cap second). The cells are one-cell regions (the acceptance's
  contract, cares_whole_interp.run_term).
- the smoke lemmas: w55 (the return, exact), w53 (retval := 8, then the return), w54 (the two out-cell stores, regions 4 then 3)
  and w11 (a heap load with its poison join, then a heap store, region 2), the last two in CPS. Each block's memory ops and jump
  targets are read from T's block and refused unless they are the shape the lemma assumes.
- the RED file (the control and the four rule mutants): w11/w54 again under `vrunVJ` and under `vrunVW` less ONE rule each, beside
  green copies under `vrunVW` itself.
bf-700 (the pin's first build): w53 called w55 as `w55 (s_retval := 8#32) ..`, and the ellipsis kept filling explicit binders PAST
TWV, into Triple's own ∀ (35 arguments for 30), so the argument was the unfolded Triple body: one error, the build's only one. w55
is now applied to its 30 arguments by name and position (the section's ten, then one per non-cap slot).
usage: python3 -I tools/mk_cares_whole_s1.py OUTDIR  (writes OUTDIR/GreenCaresWholeJ.lean and OUTDIR/GreenCaresWholeJRed.lean;
       either existing is refused)"""
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REGION_ORDER = ['name', 'call', 'bufp', 'buflenp']   # checked below against T's layout and heap cap
CELLS = ['bufp', 'buflenp']                           # one-cell regions (the acceptance's contract)
KIND = {'param': 'bits', 'slot': 'bits', 'off': 'int', 'cap': 'cap', 'phi': 'bool'}


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def die(msg):
    sys.exit('REFUSED: ' + msg)


def initial_tuple(prog):
    """The wrapper's letOp widths by bound name, and the entry state's components (tag first), from T's own term."""
    widths, e = {}, prog
    while e[0] in ('letOp', 'letE'):
        if e[0] == 'letOp':
            op = e[1]
            if isinstance(op, tuple) and op[0] == 'm' and op[1][0] == 'ofInt':
                widths[e[3]] = op[1][1]
            e = e[4]
        else:
            e = e[3]
    if e[0] != 'app':
        die('the wrapper does not end in the dispatcher application')
    comps, p = [], e[2]
    while isinstance(p, tuple) and p[0] == 'pair':
        comps.append(p[1])
        p = p[2]
    if p != ('int', 0):
        die('the entry state does not end in (int 0): %r' % (p,))
    return widths, comps


def kind_of(c, widths):
    if c[0] == 'var':
        return ('bits', widths[c[1]]) if c[1] in widths else ('cap', None)
    if c[0] == 'bits':
        return ('bits', c[1])
    if c[0] in ('int', 'bool'):
        return (c[0], None)
    die('a state component of unknown kind: %r' % (c,))


def jumps(o, out):
    if isinstance(o, tuple) and o:
        if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1][0] == 'int':
            out.append(o[2][1][1])
        for x in o:
            jumps(x, out)
    elif isinstance(o, list):
        for x in o:
            jumps(x, out)
    return out


def main(argv):
    outdir = argv[1]
    CP = load('cut_planner')
    key = 'cares_whole_j'
    name, ll, flags, tl = [p for p in CP.EXTRA if p[0] == key][0]
    prog, info, same, nbytes, sha, lname = CP.build(name, ll, flags, tl)
    if not same:
        die('T does not regenerate %s' % tl)
    body = lname + '_body'
    labels = info['labels']
    tested = len(labels) - 1                      # --no-default: the last label is the chain's final else
    layout = info['layout']
    widths, comps = initial_tuple(prog)
    if comps[0] != ('int', 0) or len(comps) != len(layout) + 1:
        die('the entry state has %d components after the tag, the layout %d slots' % (len(comps) - 1, len(layout)))
    slots = []                                    # (slot name, binder, kind, width)
    for (cls, sname), c in zip(layout, comps[1:]):
        k, w = kind_of(c, widths)
        if KIND[cls] != k:
            die('slot %s: T\'s layout says %s, its initial value is %s' % (sname, cls, k))
        b = 's_' + sname.replace('.', '_')
        slots.append((sname, b, k, w))
    caps = [s for s, _, k, _ in slots if k == 'cap']
    heap = [h for h, _ in info.get('heapcap', [])]
    if sorted(caps) != sorted(REGION_ORDER) or heap != [REGION_ORDER[1]]:
        die('regions %s, heap cap %s: not REGION_ORDER %s with the heap second' % (caps, heap, REGION_ORDER))
    ptrs = [n for t, n in info['params'] if t == 'ptr']
    if not all(c in ptrs for c in CELLS):
        die('a cell is not a pointer parameter: %s vs %s' % (CELLS, ptrs))
    ret_slot = [i for i, (s, _, _, _) in enumerate(slots) if s == 'retval']
    if len(ret_slot) != 1:
        die('no unique retval slot')
    sp = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'splice_default.py'), os.path.join(ROOT, tl), body,
                         str(tested - 1)], capture_output=True, text=True)
    if sp.returncode:
        die('splice_default rc %d: %s' % (sp.returncode, sp.stderr))
    dret = sp.stdout.strip()

    # the smoke blocks, read from T: jump targets and memory ops (a poison join's else-arm load is a probe the stepper never
    # takes; it is listed and excluded by its offset -1)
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
    want = {tested: ([], []), 53: ([tested], []), 54: ([tested], [('store', 'buflenp'), ('store', 'bufp')]),
            11: ([13], [('load', 'call'), ('store', 'call')])}
    shown = []
    for k, (js, ms) in want.items():
        lab, b = bl[k]
        gj = sorted(set(jumps(b, [])))
        allm = memops(b, {}, [])
        gm = [(op, c) for op, c, probe in allm if not probe]
        shown.append('b%d %s: jumps %s, memory %s, poison-join probes %d' % (k, lab, gj, gm, sum(p for _, _, p in allm)))
        if gj != js or gm != ms:
            die('b%d: jumps %s and memory %s, the lemma assumes %s and %s' % (k, gj, gm, js, ms))
    if bl[tested][1][0] != 'ret' or slot_name(bl[tested][1][1]) != 'retval':
        die('the default returns %s, not retval' % slot_name(bl[tested][1][1]))

    # ---- text
    def binders(sel):
        """`(b : T)` groups for the selected slots, in layout order."""
        ty = {'bits': lambda w: 'BitVec %d' % w, 'int': lambda w: 'Int', 'cap': lambda w: 'Int', 'bool': lambda w: 'Bool'}
        return ' '.join('(%s : %s)' % (b, ty[k](w)) for s, b, k, w in slots if sel(s, k))

    def atom(b, k, w):
        return {'bits': '(.const (.bits .w%d %s))' % (w, b) if w else None, 'int': '(.const (.int %s))' % b,
                'cap': '(.const (.cap %s))' % b, 'bool': '(.const (.bool %s))' % b}[k]

    sw_bind = '(n : Nat) ' + binders(lambda s, k: True)
    close = 0
    parts = []
    for s, b, k, w in slots:
        parts.append('(.pair %s ' % atom(b, k, w))
        close += 1
    sw_text = '.pair (.const (.int n)) ' + ''.join(parts) + '(.const (.int 0))' + ')' * close
    # TWV: the cap slots are the region bases
    base = {s: s for s in caps}
    reg_b = ' '.join(REGION_ORDER)
    nc = [(s, b, k, w) for s, b, k, w in slots if k != 'cap']
    nc_bind = binders(lambda s, k: k != 'cap')

    def args(over=None):
        over = over or {}
        out = []
        for s, b, k, w in slots:
            out.append(over.get(s, base[s] if k == 'cap' else b))
        return ' '.join(out)

    def twv_args(over=None):
        over = over or {}
        return ' '.join(over.get(s, b) for s, b, k, w in nc)

    L = {'name': 'Ln', 'call': 'Lc', 'bufp': '1', 'buflenp': '1'}
    pre_f = {'name': 'fn', 'call': 'gC', 'bufp': 'gB', 'buflenp': 'gL'}
    post_f = {'name': 'fn', 'call': 'hC', 'bufp': 'hB', 'buflenp': 'hL'}

    def chain(fs):
        return ' ∗ '.join('RegionAt %s %s %s' % (r, L[r], fs[r]) for r in REGION_ORDER)

    TW = 'TWV ' + reg_b + ' Ln Lc fn'
    flagtxt = ' '.join(CP.FLAG_ARGV[f] for f, v in flags.items() if v)
    rv = slots[ret_slot[0]][1]
    head = f'''/-
  STATUS-vir row 792 S1 (PREDICTIONS-CARES-WHOLE-S1; GENERATED by tools/mk_cares_whole_s1.py, do not edit): the VALUE skeleton of
  the whole of c-ares ares_create_query 1.12.0 over its HARDENED term (TL_cares_whole_mcvj.lean, T: {flagtxt}),
  in GreenCaresFixedCvJ's form (lines 1–60) with TFjV's value triple: the chain of {tested} tested blocks and the default
  (`splitN {2 * tested}`), the default spliced by tools/splice_default.py, the state `sW` with one binder per slot of T's layout
  ({len(slots)} after the tag; kinds read from T's initial tuple), and FOUR regions, {', '.join(REGION_ORDER)} (the last two one
  cell each), `∗` right-nested. The smoke lemmas: w55 (the return), w53 (retval := 8, then the return), w54 (both out-cell
  stores, then the return) and w11 (a heap load with its poison join, then a heap store, then block 13); w54 and w11 in CPS.
  The stores into regions 2-4 and the load from region 2 step by Brownfield.S2B.StepW's rules (`vrunVW`).
-/
import Brownfield.CaresWholeWjProbe
import Brownfield.S2B.StepW

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2

def DlWj : Tm₂ := raiseT {body}
def FatWj : Atom₂ := .fix tunit tunit DlWj

/-- T's dispatcher for the whole is a `chain` of {tested} tested blocks and a default (kernel-checked, every tag). -/
theorem wj_chain : {body} =
    chain 0 (splitN {2 * tested} {body}).1 (splitN {2 * tested} {body}).2 := rfl
example : (splitN {2 * tested} {body}).1.length = {tested} := rfl

/-- The default (block {tested}, `{labels[-1]}`): `ret retval`, slot {ret_slot[0] + 1} of T's layout (spliced, never typed). -/
def dRetW : Code := {dret}
theorem wj_default : (splitN {2 * tested} {body}).2 = dRetW := rfl

theorem FatWj_subst (k : Nat) (v : Atom₂) : Atom.subst FatWj k v = FatWj :=
  Atom.subst_wfB FatWj v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, then one component per slot of T's layout ({', '.join(s for s, _, _, _ in slots)}). -/
def sW {sw_bind} : Atom₂ :=
  {sw_text}

/-- The value post: the result is v0, and the four regions hold hC, hB, hL beside name's fn. -/
def PostW ({reg_b} : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int) : Atom₂ → Assn :=
  fun v σ => v = v0 ∧ ({chain(post_f)}) σ

/-- The value triple from block n's entry, with the heap's and the two cells' contents gC, gB, gL. -/
def TWV ({reg_b} : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int) (n : Nat)
    {nc_bind}
    (gC gB gL : Int → Int) : Prop :=
  Triple ({chain(pre_f)}) (.app FatWj (sW n {args()}))
    (PostW {reg_b} Ln Lc fn v0 hC hB hL)

theorem goWj {{P : Assn}} {{Q : Atom₂ → Assn}} {{a v : Atom₂}} {{c : Code}} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatWj)) = some (.const (.int t)))
    (hb : (splitN {2 * tested} {body}).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatWj) Q) : Triple P (.app FatWj a) Q :=
  enter t wj_chain ha hv hb h

theorem goRWj {{P : Assn}} {{Q : Atom₂ → Assn}} {{a v : Atom₂}} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatWj)) = some (.const (.int {tested})))
    (h : Triple P (((raiseT dRetW).subst 0 v).subst 0 FatWj) Q) : Triple P (.app FatWj a) Q := by
  rw [← wj_default] at h
  exact enter_default {tested} wj_chain ha hv rfl h

theorem jWj {{P : Assn}} {{Q : Atom₂ → Assn}} {{a a' v : Atom₂}} (h : Triple P (.app FatWj a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatWj a) Q :=
  jump_congr h ha ha'

section
variable ({reg_b} : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
'''

    def smoke(nm, run, suffix=''):
        if nm == 'w54':
            return f'''
/-- Block 54 (`{bl[54][0]}`): *buflenp := buflen (region 4), *bufp := 1 (region 3), retval := 0, then block 55; in CPS. -/
theorem w54{suffix} {nc_bind} (gC gB gL : Int → Int)
    (H : ∀ (r : BitVec 32) (gB' gL' : Int → Int), {TW} v0 hC hB hL 55 {twv_args({'retval': 'r'})} gC gB' gL') :
    {TW} v0 hC hB hL 54 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 54 rfl rfl rfl ?_; {run} FatWj_subst
  exact jWj (H _ _ _) rfl rfl
'''
        if nm == 'w11':
            q = [b for s, b, k, w in slots if s == 'q'][0]
            return f'''
/-- Block 11 (`{bl[11][0]}`): a heap load at q + 2 with its poison join (the byte fact), then a heap store there (region 2),
  then block 13; in CPS. -/
theorem w11{suffix} {nc_bind} (gC gB gL : Int → Int)
    (hq0 : 0 ≤ {q} + 2) (hqL : {q} + 2 < (Lc : Int))
    (hb : 0 ≤ gC (call + ({q} + 2)) ∧ gC (call + ({q} + 2)) ≤ 255)
    (H : ∀ gC' : Int → Int, {TW} v0 hC hB hL 13 {twv_args()} gC' gB gL) :
    {TW} v0 hC hB hL 11 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 11 rfl rfl rfl ?_; {run} FatWj_subst
  exact jWj (H _) rfl rfl
'''
        if nm == 'w13':   # row 792 S3a (--s3a): the --gep-chain probe
            q = [b for s, b, k, w in slots if s == 'q'][0]
            return f'''
/-- Block 13 (`{bl[13][0]}`): QDCOUNT's two bytes at q + 4 and q + 5 (region 2), each store after its --gep-chain probe at
  q + 3 (a FALSE test and an in-bounds load: `letIteF_rule`), then a value branch on max_udp_size to block 14 or 15; in CPS. -/
theorem w13{suffix} {nc_bind} (gC gB gL : Int → Int)
    (hq0 : 0 ≤ {q}) (hqL : {q} + 5 < (Lc : Int))
    (H14 : ∀ gC' : Int → Int, {TW} v0 hC hB hL 14 {twv_args()} gC' gB gL)
    (H15 : ∀ gC' : Int → Int, {TW} v0 hC hB hL 15 {twv_args()} gC' gB gL) :
    {TW} v0 hC hB hL 13 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 13 rfl rfl rfl ?_; {run} FatWj_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
  · exact jWj (H14 _) rfl rfl
  · exact jWj (H15 _) rfl rfl
'''
        raise ValueError(nm)

    green = head + f'''
/-- Block {tested} (return): `ret retval`, into PostW, the regions holding the post's contents. -/
theorem w55 {nc_bind} :
    {TW} (.const (.bits .w32 {rv})) hC hB hL {tested} {twv_args()} hC hB hL := by
  unfold TWV; refine goRWj rfl rfl ?_; unfold dRetW
  vrunVJ FatWj_subst; exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)

/-- Block 53 (`{bl[53][0]}`, the 255-byte check failed): retval := 8 (ARES_EBADNAME), then block 55. -/
theorem w53 {nc_bind} :
    {TW} (.const (.bits .w32 8#32)) hC hB hL 53 {twv_args()} hC hB hL := by
  unfold TWV; refine goWj 53 rfl rfl rfl ?_; vrunVJ FatWj_subst
  exact jWj (w55 {reg_b} Ln Lc fn hC hB hL {twv_args({s: ('8#32' if s == 'retval' else '_') for s, _, _, _ in nc})}) rfl rfl
''' + smoke('w54', 'vrunVW') + smoke('w11', 'vrunVW') + '''
end

end Brownfield.WJ

#print axioms Brownfield.ldM
#print axioms Brownfield.stM
#print axioms Brownfield.st3
#print axioms Brownfield.st4
#print axioms Brownfield.WJ.wj_chain
#print axioms Brownfield.WJ.w55
#print axioms Brownfield.WJ.w53
#print axioms Brownfield.WJ.w54
#print axioms Brownfield.WJ.w11
'''
    rules = ['ldM', 'stM', 'st3', 'st4']
    muts = {'noLdM': 'ldM', 'noStM': 'stM', 'noSt3': 'st3', 'noSt4': 'st4'}
    red = f'''/-
  STATUS-vir row 792 S1 (PREDICTIONS-CARES-WHOLE-S1 WS1-4/WS1-5; GENERATED by tools/mk_cares_whole_s1.py, do not edit): the RED
  file. w11 and w54 of GreenCaresWholeJ, restated (a) under `vrunVJ`, the two-region stepper (the control: neither steps), (b)
  under `vrunVW` less ONE of its four rules (each rule's mutant reds the lemma that needs it), and (c) under `vrunVW` itself
  (green, so a red here is the stepper's, not the restatement's).
-/
import Brownfield.GreenCaresWholeJ

'''
    for mname, drop in muts.items():
        keep = [r for r in rules if r != drop]
        alts = '\n'.join('  | (refine Brownfield.%s rfl ⟨?_, ?_⟩ ?_; omega; omega)' % r for r in keep)
        red += f'''macro "vstepVW_{mname}" : tactic => `(tactic| first
  | vstepVJ
{alts})
syntax "vrunVW_{mname} " ident : tactic
macro_rules
  | `(tactic| vrunVW_{mname} $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepVW_{mname}; try vnorm $h))))

'''
    red += f'''namespace Brownfield.WJR
open VIRC VIRL1 VIRL2
open Brownfield.WJ (TWV goWj jWj FatWj_subst)

section
variable ({reg_b} : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (hC hB hL : Int → Int)
'''
    red += smoke('w54', 'vrunVW', '_green') + smoke('w11', 'vrunVW', '_green')
    red += smoke('w54', 'vrunVJ', '_J') + smoke('w11', 'vrunVJ', '_J')
    red += smoke('w11', 'vrunVW_noLdM', '_noLdM') + smoke('w11', 'vrunVW_noStM', '_noStM')
    red += smoke('w54', 'vrunVW_noSt3', '_noSt3') + smoke('w54', 'vrunVW_noSt4', '_noSt4')
    red += '''
end

end Brownfield.WJR
'''
    if '--s3b' in argv[2:]:
        # row 792 S3b (PREDICTIONS-CARES-WHOLE-S3B): b4 and b52, the blocks holding the whole's four selects, each under
        # max_udp_size.addr = 0 and ≠ 0; a jump's continuation quantifies exactly the slots that jump CHANGES (read from T)
        ty = {'bits': lambda w: 'BitVec %d' % w, 'int': lambda w: 'Int', 'bool': lambda w: 'Bool'}

        def changed(block, target):
            out = set()

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1] == ('int', target):
                        comps, p = [], o[2][2]
                        while isinstance(p, tuple) and p[0] == 'pair':
                            comps.append(p[1])
                            p = p[2]
                        for (s, b, k, w), cpt in zip(slots, comps):
                            if slot_name(cpt) != s:
                                out.add(s)
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(block)
            return [s for s, _, _, _ in slots if s in out]

        def cont(k, t):
            ch = changed(bl[k][1], t)
            if any(s in REGION_ORDER for s in ch):
                die('b%d -> %d changes a cap slot: %s' % (k, t, ch))
            binds = ' '.join('(n%s : %s)' % (b[1:], ty[kk](w)) for s, b, kk, w in slots if s in ch)
            over = {s: 'n' + b[1:] for s, b, kk, w in slots if s in ch}
            q = ('∀ %s, ' % binds) if binds else ''
            return ch, f'(H{t} : {q}{TW} v0 hC hB hL {t} {twv_args(over)} gC gB gL)', len(ch)

        # the branch order: b52's `if cmp164 then 53 else 54`; ite_cases takes the TRUE arm first
        if sorted(set(jumps(bl[52][1], []))) != [53, 54]:
            die('b52 does not jump to 53 / 54')
        if sorted(set(jumps(bl[4][1], []))) != [5, 6]:
            die('b4 does not jump to 5 / 6')
        sec = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
               '(hC hB hL : Int → Int)\n')

        def w4(sfx, udp, run):   # b4's branch `if True then 6 else 5` is decided by the stepper: only H6 is used
            ch, h6, n = cont(4, 6)
            cond = 's_max_udp_size_addr %s 0#32' % ('=' if udp == 0 else '≠')
            return f'''
/-- Block 4 (`{bl[4][0]}`) with max_udp_size {'= 0' if udp == 0 else '≠ 0'}: len := len + 2 + 12 + 4 + (11 or 0), its two selects
  decided by the context; the heap's NULL test is T's `true` (C2), so block 6; in CPS. -/
theorem w4{sfx} {nc_bind} (gC gB gL : Int → Int) (hu : {cond})
    {h6} :
    {TW} v0 hC hB hL 4 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 4 rfl rfl rfl ?_; {run} FatWj_subst
  exact jWj (H6 {' '.join('_' for _ in range(n))}) rfl rfl
'''

        def w52(sfx, udp, run):
            _, h53, n53 = cont(52, 53)
            _, h54, n54 = cont(52, 54)
            cond = 's_max_udp_size_addr %s 0#32' % ('=' if udp == 0 else '≠')
            return f'''
/-- Block 52 (`{bl[52][0]}`) with max_udp_size {'= 0' if udp == 0 else '≠ 0'}: buflen := q − buf, its two selects decided by the
  context, then the 255-byte test (a value branch) to 53 (too long) or 54; in CPS. -/
theorem w52{sfx} {nc_bind} (gC gB gL : Int → Int) (hu : {cond})
    {h53}
    {h54} :
    {TW} v0 hC hB hL 52 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 52 rfl rfl rfl ?_; {run} FatWj_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
  · exact jWj (H53 {' '.join('_' for _ in range(n53))}) rfl rfl
  · exact jWj (H54 {' '.join('_' for _ in range(n54))}) rfl rfl
'''
        g4 = ('/-\n  STATUS-vir row 792 S3b (PREDICTIONS-CARES-WHOLE-S3B; GENERATED by tools/mk_cares_whole_s1.py --s3b, do not '
              'edit): the\n  whole\'s four LLVM selects (b4, b52) stepped by Brownfield.S2B.StepS (`vrunVWS`), each block under '
              'max_udp_size = 0\n  and ≠ 0. A jump\'s continuation quantifies the slots the jump changes: b4 → 6 %s; b52 → '
              '53/54 %s.\n-/\nimport Brownfield.GreenCaresWholeJ\nimport Brownfield.S2B.StepS\n\nnamespace Brownfield.WJ\n'
              'open VIRC VIRL1 VIRL2\n\n' % (cont(4, 6)[0], cont(52, 53)[0]) + sec
              + w4('', 0, 'vrunVWS') + w4('n', 1, 'vrunVWS') + w52('', 0, 'vrunVWS') + w52('n', 1, 'vrunVWS')
              + '\nend\n\nend Brownfield.WJ\n\n#print axioms Brownfield.letSelT_rule\n#print axioms Brownfield.letSelF_rule\n'
              + ''.join('#print axioms Brownfield.WJ.%s\n' % a for a in ('w4', 'w4n', 'w52', 'w52n')))
        r4 = ('/-\n  STATUS-vir row 792 S3b (PREDICTIONS-CARES-WHOLE-S3B; GENERATED by tools/mk_cares_whole_s1.py --s3b, do not '
              'edit): the\n  RED file. w4 and w52 (max_udp_size = 0) under `vrunVWF` (no select rule: the control), beside '
              '`vrunVWS` twins.\n-/\nimport Brownfield.GreenCaresWholeJ\nimport Brownfield.S2B.StepS\n\n'
              'namespace Brownfield.WJR4\nopen VIRC VIRL1 VIRL2\nopen Brownfield.WJ (TWV goWj jWj FatWj_subst)\n\n' + sec
              + w4('_F', 0, 'vrunVWF') + w52('_F', 0, 'vrunVWF') + w4('_green', 0, 'vrunVWS') + w52('_green', 0, 'vrunVWS')
              + '\nend\n\nend Brownfield.WJR4\n')
        for fn_, txt in (('GreenCaresWholeJS3b.lean', g4), ('GreenCaresWholeJS3bRed.lean', r4)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS3b.lean, GreenCaresWholeJS3bRed.lean: b4 -> 6 changes %s; b52 -> 53 %s, -> 54 %s' % (
            cont(4, 6)[0], cont(52, 53)[0], cont(52, 54)[0]))
        return 0
    if '--s3a' in argv[2:]:
        # row 792 S3a (PREDICTIONS-CARES-WHOLE-S3A): b13 read from T, then w13 under vrunVWF (green), and in the red file under
        # vrunVW (which has no rule for the probe's false arm) beside a vrunVWF twin
        lab13, b13 = bl[13]
        gj = sorted(set(jumps(b13, [])))
        probes = [o for o in memops(b13, {}, []) if o[0] == 'load']
        stores = [o for o in memops(b13, {}, []) if o[0] == 'store']
        if gj != [14, 15] or [c for _, c, _ in stores] != ['call', 'call'] or [c for _, c, _ in probes] != ['call', 'call']:
            die('b13: jumps %s, stores %s, probe loads %s: not the shape w13 assumes' % (gj, stores, probes))
        sec = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
               '(hC hB hL : Int → Int)\n')
        g3 = ('/-\n  STATUS-vir row 792 S3a (PREDICTIONS-CARES-WHOLE-S3A; GENERATED by tools/mk_cares_whole_s1.py --s3a, do not '
              'edit): the\n  first --gep-chain probes stepped, in block 13 of the whole (two probes, two heap stores, a value '
              'branch), by\n  Brownfield.S2B.StepG\'s `letIteF_rule` (`vrunVWF`).\n-/\nimport Brownfield.GreenCaresWholeJ\n'
              'import Brownfield.S2B.StepG\n\nnamespace Brownfield.WJ\nopen VIRC VIRL1 VIRL2\n\n' + sec
              + smoke('w13', 'vrunVWF') + '\nend\n\nend Brownfield.WJ\n\n#print axioms Brownfield.letIteF_rule\n'
              '#print axioms Brownfield.WJ.w13\n')
        r3 = ('/-\n  STATUS-vir row 792 S3a (PREDICTIONS-CARES-WHOLE-S3A; GENERATED by tools/mk_cares_whole_s1.py --s3a, do not '
              'edit): the\n  RED file. w13 under `vrunVW` (no rule for a probe\'s false arm: the control) beside a `vrunVWF` '
              'twin.\n-/\nimport Brownfield.GreenCaresWholeJ\nimport Brownfield.S2B.StepG\n\nnamespace Brownfield.WJR3\n'
              'open VIRC VIRL1 VIRL2\nopen Brownfield.WJ (TWV goWj jWj FatWj_subst)\n\n' + sec
              + smoke('w13', 'vrunVW', '_W') + smoke('w13', 'vrunVWF', '_green') + '\nend\n\nend Brownfield.WJR3\n')
        for fn_, txt in (('GreenCaresWholeJS3a.lean', g3), ('GreenCaresWholeJS3aRed.lean', r3)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS3a.lean, GreenCaresWholeJS3aRed.lean: b13 %s jumps %s, stores %s, probe loads %d' % (
            lab13, gj, [c for _, c, _ in stores], len(probes)))
        return 0
    for fn_, txt in (('GreenCaresWholeJ.lean', green), ('GreenCaresWholeJRed.lean', red)):
        with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
            f.write(txt)
    print('wrote GreenCaresWholeJ.lean, GreenCaresWholeJRed.lean: tested blocks %d (splitN %d), default %s, %d slots (%s), '
          'regions %s, heap %s; TL IDENTICAL (%d B sha256/12=%s)' % (
              tested, 2 * tested, labels[-1], len(slots), ' '.join('%s:%s%s' % (s, k, w or '') for s, _, k, w in slots),
              REGION_ORDER, heap, nbytes, sha))
    for s in shown:
        print('  ' + s)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
