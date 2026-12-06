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
    if '--s4a' in argv[2:]:
        # row 792 S4a (PREDICTIONS-CARES-WHOLE-S4A): the EXACT tail. S3b's w52 drops the 255-byte condition and S1's w54 forgets
        # both cells, so S4 first needs b52 with its test read back (w52X: max_udp_size = 0, w52nX: ≠ 0) and b54 with both cells
        # and retval (w54X). Read from T, refused otherwise: b52's base (271), its select's arms (11 / 0) on the udp test, the
        # test `ult (sext (base + sel)) buflen` with buflen := ofInt 64 (q - 0) the only slot either jump changes, then 53 / 54;
        # b54's two cell stores (buflenp := toIntU 32 (trunc 32 buflen), bufp := 1) and its jump setting retval := 0 alone.
        # Probes 12 and 13 (bf-754, bf-755) read the forms and proved the tools first.
        BM = load('block_map')
        env = {}

        def bind_all(o):
            if isinstance(o, tuple) and o:
                if o[0] == 'letOp' and o[1] not in ('load', 'store'):
                    v = (o[1], o[2])
                    if env.setdefault(o[3], v) != v:
                        die('%s is bound twice, differently' % o[3])
                if o[0] == 'letE' and isinstance(o[1], tuple) and o[1][0] == 'ite':
                    v = ('sel', o[1])
                    if env.setdefault(o[2], v) != v:
                        die('%s is bound twice, differently' % o[2])
                for x in o:
                    bind_all(x)
            elif isinstance(o, list):
                for x in o:
                    bind_all(x)
        b52, b54 = bl[52][1], bl[54][1]
        bind_all(b52)
        bind_all(b54)
        if b52[0] == 'ite':
            die('b52 opens with an ite: not the straight-line test this lemma assumes')
        e = b52
        while e[0] in ('letOp', 'letE'):
            e = e[4] if e[0] == 'letOp' else e[3]
        if e[0] != 'ite' or e[1][0] != 'var':
            die('b52 does not end in an ite on a bound test')
        cmpv = env.get(e[1][1])
        if cmpv is None or cmpv[0] != ('m', ('cmp', 'ult', 64)):
            die('b52 tests %r, not an ult 64' % (cmpv,))
        conv, blv = cmpv[1]
        sx = env.get(conv[1]) if conv[0] == 'var' else None
        if sx is None or sx[0] != ('m', ('sext', 32, 64)):
            die('the ult\'s left operand is not a sext 32 64')
        ad = env.get(sx[1][0][1]) if sx[1][0][0] == 'var' else None
        if ad is None or ad[0] != ('m', ('chk', 'addNsw', 32)) or ad[1][0][0] != 'bits':
            die('the bound is not base + select by a checked add')
        base = ad[1][0][2]
        sel = env.get(ad[1][1][1]) if ad[1][1][0] == 'var' else None
        if sel is None or sel[0] != 'sel':
            die('the bound\'s second operand is not a select')
        scond, sthen, selse = sel[1][1], sel[1][2], sel[1][3]
        if scond[0] != 'prim' or scond[1] != 'not' or sthen[0] != 'ret' or selse != ('ret', ('bits', 32, 0)):
            die('the select is not `not[udp = 0] ? E : 0`: %r' % (sel[1],))
        eadd = sthen[1][2]
        tv = env.get(scond[2][0][1])
        if tv is None or tv[0] != ('m', ('cmp', 'eq', 32)) or tv[1][1] != ('bits', 32, 0):
            die('the select tests %r, not a 32-bit slot against 0' % (tv,))
        u_slot = slot_name(tv[1][0])
        bv = env.get(blv[1]) if blv[0] == 'var' else None
        if bv is None or bv[0] != ('m', ('ofInt', 64)) or BM.short(bv[1][0]) != 'sub[x.%d, (0,)]' % names.index('q'):
            die('buflen is not ofInt 64 (q - 0): %r' % (bv,))
        then_j, else_j = sorted(set(jumps(e[2], []))), sorted(set(jumps(e[3], [])))
        if (then_j, else_j) != ([53], [54]):
            die('b52: the test jumps %s / %s, not [53] / [54]' % (then_j, else_j))

        def chg(k, t):
            out = set()

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1] == ('int', t):
                        comps, p = [], o[2][2]
                        while isinstance(p, tuple) and p[0] == 'pair':
                            comps.append(p[1])
                            p = p[2]
                        out.update((s, BM.short(c)) for (s, _, _, _), c in zip(slots, comps) if slot_name(c) != s)
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(bl[k][1])
            return sorted(out)
        if [s for s, _ in chg(52, 53)] != ['buflen'] or [s for s, _ in chg(52, 54)] != ['buflen']:
            die('b52\'s jumps change %s / %s, not buflen alone' % (chg(52, 53), chg(52, 54)))
        if chg(54, 55) != [('retval', '(32, 0)')]:
            die('b54 -> 55 changes %s, not retval := 0 alone' % (chg(54, 55),))
        st54 = []

        def walk54(o):
            if isinstance(o, tuple) and o:
                if o[0] == 'letE' and isinstance(o[1], tuple) and o[1][0] == 'ret':
                    env54[o[2]] = slot_name(o[1][1])
                if o[0] == 'letOp' and o[1] == 'store':
                    st54.append((env54.get(o[2][0][1]), o[2][1], o[2][2]))
                for x in o:
                    walk54(x)
        env54 = {}
        walk54(b54)
        if len(st54) != 2 or st54[0][0] != 'buflenp' or st54[1][0] != 'bufp' or st54[0][1] != ('int', 0) \
                or st54[1][1] != ('int', 0) or st54[1][2] != ('int', 1):
            die('b54 stores %r, not *buflenp then *bufp := 1' % (st54,))
        lv = env.get(st54[0][2][1])
        tr = env.get(lv[1][0][1]) if lv and lv[0] == ('m', ('toIntU', 32)) else None
        if tr is None or tr[0] != ('m', ('trunc', 32, 64)) or slot_name(tr[1][0]) != 'buflen':
            die('*buflenp is not toIntU 32 (trunc 32 buflen): %r' % (lv,))
        ub = {s: b for s, b, _, _ in slots}[u_slot]
        b0, b1 = base, base + eadd
        sec6 = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
                '(hC hB hL : Int → Int)\n')
        dbq = binders(lambda s, k: k != 'cap' and s != 'q')
        tools4a = f'''
/-- Block 52's 255-byte test with {u_slot} = 0, in the stepper's form (probe 12, bf-754), read back (probe 13, bf-755). -/
theorem rdCap0 (q : Int) (hq0 : 0 ≤ q) (hq : q < 9223372036854775808) :
    Cmp.ult.ap (BitVec.signExtend WPair.p32_64.hi.n ({base}#Width.w32.n + 0#Width.w32.n)) (BitVec.ofInt Width.w64.n (q - 0))
      = decide ({b0} < q) := by
  show BitVec.ult (BitVec.signExtend 64 ({base}#32 + 0#32)) (BitVec.ofInt 64 (q - 0)) = decide ({b0} < q)
  have h1 : BitVec.signExtend 64 ({base}#32 + 0#32) = {b0}#64 := by decide
  rw [h1]
  simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Int.sub_zero]
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

/-- The same with {u_slot} ≠ 0: the bound is {base} + {eadd}. -/
theorem rdCap{eadd} (q : Int) (hq0 : 0 ≤ q) (hq : q < 9223372036854775808) :
    Cmp.ult.ap (BitVec.signExtend WPair.p32_64.hi.n ({base}#Width.w32.n + {eadd}#Width.w32.n)) (BitVec.ofInt Width.w64.n (q - 0))
      = decide ({b1} < q) := by
  show BitVec.ult (BitVec.signExtend 64 ({base}#32 + {eadd}#32)) (BitVec.ofInt 64 (q - 0)) = decide ({b1} < q)
  have h1 : BitVec.signExtend 64 ({base}#32 + {eadd}#32) = {b1}#64 := by decide
  rw [h1]
  simp only [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Int.sub_zero]
  apply decide_eq_decide.mpr
  constructor <;> intro h <;> omega

/-- Block 54's stored length, `toIntU 32 (trunc 32 buflen)` with buflen = `ofInt 64 (q - 0)`, reads back as q. -/
theorem bl32 (q : Int) (hq0 : 0 ≤ q) (hq : q < 4294967296) :
    (((BitVec.setWidth WPair.p32_64.lo.n (BitVec.ofInt Width.w64.n (q - 0))).toNat : Nat) : Int) = q := by
  show (((BitVec.setWidth 32 (BitVec.ofInt 64 (q - 0))).toNat : Nat) : Int) = q
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt, Int.sub_zero]
  omega
'''

        def w52x(nm, zero, bound, flip=False):
            hu = '%s = 0#32' % ub if zero else '%s ≠ 0#32' % ub
            rd = 'rdCap0' if zero else 'rdCap%d' % eadd
            t53, t54 = ('¬ %d < q' % bound, '%d < q' % bound) if flip else ('%d < q' % bound, '¬ %d < q' % bound)
            blt = '(BitVec.ofInt 64 (q - 0))'
            return f'''
/-- Block 52 (`{bl[52][0]}`) with {u_slot} {'= 0' if zero else '≠ 0'}: buflen := q, then the 255-byte test READ BACK: 53 when
  {b0 if zero else b1} < q (too long), else 54; in CPS. -/
theorem {nm} {dbq} (q : Int) (gC gB gL : Int → Int) (hu : {hu}) (hq0 : 0 ≤ q) (hq : q < 9223372036854775808)
    (H53 : {t53} → {TW} v0 hC hB hL 53 {twv_args({'buflen': blt, 'q': 'q'})} gC gB gL)
    (H54 : {t54} → {TW} v0 hC hB hL 54 {twv_args({'buflen': blt, 'q': 'q'})} gC gB gL) :
    {TW} v0 hC hB hL 52 {twv_args({'q': 'q'})} gC gB gL := by
  unfold TWV; refine goWj 52 rfl rfl rfl ?_; vrunVWS FatWj_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jWj (H53 (of_decide_eq_true (({rd} q hq0 hq).symm.trans hc))) rfl rfl
  · exact jWj (H54 (of_decide_eq_false (({rd} q hq0 hq).symm.trans hc))) rfl rfl
'''

        def w54x(nm, cell='1'):
            return f'''
/-- Block 54 (`{bl[54][0]}`): *buflenp := toIntU 32 (trunc 32 buflen) (region 4), *bufp := 1 (region 3), retval := 0, then
  block 55; in CPS, both cells and retval exact (S1's w54 forgot them). -/
theorem {nm} {nc_bind} (gC gB gL : Int → Int)
    (H55 : {TW} v0 hC hB hL 55 {twv_args({'retval': '(BitVec.ofNat 32 0)'})} gC (Function.update gB (bufp + 0) {cell})
      (Function.update gL (buflenp + 0) (((BitVec.setWidth 32 s_buflen).toNat : Nat) : Int))) :
    {TW} v0 hC hB hL 54 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 54 rfl rfl rfl ?_; vrunVW FatWj_subst
  exact jWj H55 rfl rfl
'''
        g10 = ('/-\n  STATUS-vir row 792 S4a (PREDICTIONS-CARES-WHOLE-S4A; GENERATED by tools/mk_cares_whole_s1.py --s4a, do not edit): '
               'the\n  whole\'s EXACT tail: block 52 with its 255-byte test read back (both max_udp_size cases) and block 54 with '
               'both cells\n  and retval, in CPS.\n-/\nimport Brownfield.GreenCaresWholeJS3b\n\n'
               'namespace Brownfield.WJ\nopen VIRC VIRL1 VIRL2\n' + tools4a + '\n' + sec6
               + w52x('w52X', True, b0) + w52x('w52nX', False, b1) + w54x('w54X') + '\nend\n\nend Brownfield.WJ\n\n'
               + ''.join('#print axioms Brownfield.WJ.%s\n' % a for a in (
                   'rdCap0', 'rdCap%d' % eadd, 'bl32', 'w52X', 'w52nX', 'w54X')))
        r10 = ('/-\n  STATUS-vir row 792 S4a (PREDICTIONS-CARES-WHOLE-S4A; GENERATED by tools/mk_cares_whole_s1.py --s4a, do not edit): '
               'the\n  RED file: w52X_flip (the two branches\' conditions exchanged), w52nX_off (the OPT bound one less) and '
               'w54X_cell0 (*bufp := 0\n  claimed).\n-/\nimport Brownfield.GreenCaresWholeJS4a\n\n'
               'namespace Brownfield.WJR10\nopen VIRC VIRL1 VIRL2\n'
               'open Brownfield.WJ (TWV goWj jWj FatWj_subst rdCap0 rdCap%d)\n\n' % eadd + sec6
               + w52x('w52X_flip', True, b0, flip=True) + w52x('w52nX_off', False, b1 - 1) + w54x('w54X_cell0', cell='0')
               + '\nend\n\nend Brownfield.WJR10\n')
        for fn_, txt in (('GreenCaresWholeJS4a.lean', g10), ('GreenCaresWholeJS4aRed.lean', r10)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS4a.lean, GreenCaresWholeJS4aRed.lean: b52 base %d, select %d on %s, buflen := ofInt 64 '
              '(q - 0); b54 stores %s' % (base, eadd, u_slot, [(r, BM.short(v)) for r, _, v in st54]))
        return 0
    if '--s3c2d' in argv[2:]:
        # row 792 S3c-2d (PREDICTIONS-CARES-WHOLE-S3C-2D): b46 (the question's tail: the root 0, then type and class, each store
        # an APPEND past the label output P, |P| = q; then the max_udp_size test) and b51 (the OPT record: its stores land INSIDE
        # the memset's K zeros), each ONE lemma in CPS with an exact heap. Everything the statements say is READ from T and
        # refused otherwise: the movechk guard heading each block, the jump targets, the slots a jump changes (q alone), q's
        # increment, and each store in the arm the guard takes (q + 1 ≠ 0): its offset from q and its byte (a literal, or a
        # slot's high or low byte through T's ashr / and 255 / trunc 8 / toIntU chain). Probes 10 and 11 (bf-750, bf-751) read
        # both stops first.
        BM = load('block_map')
        qn = 'x.%d' % names.index('q')
        by_slot = {s: b for s, b, _, _ in slots}
        wid = {s: w for s, _, _, w in slots}

        def offq(o):
            """an offset q + c as c; None for anything else."""
            if slot_name(o) == 'q':
                return 0
            if isinstance(o, tuple) and o[0] == 'prim' and o[1] == 'add' and len(o[2]) == 2 and o[2][1][0] == 'int':
                c = offq(o[2][0])
                return None if c is None else c + o[2][1][1]
            return None

        def lean_off(o):
            """T's own text of an offset q + c (`q + 1 + 4`), so a jump's state matches it by rfl."""
            if slot_name(o) == 'q':
                return 'q'
            return '%s + %d' % (lean_off(o[2][0]), o[2][1][1])

        def guard(k):
            b = bl[k][1]
            if b[0] != 'ite' or BM.short(b[1]) != 'eq[add[%s, (1,)], (0,)]' % qn:
                die('b%d does not open with the movechk guard q + 1 = 0' % k)
            return b[3]          # the arm the guard takes: q ≥ 0, so q + 1 ≠ 0

        env = {}

        def bind_all(o):
            if isinstance(o, tuple) and o:
                if o[0] == 'letOp' and o[1] not in ('load', 'store'):
                    v = (o[1], o[2])
                    if env.setdefault(o[3], v) != v:
                        die('%s is bound twice, differently' % o[3])
                for x in o:
                    bind_all(x)
            elif isinstance(o, list):
                for x in o:
                    bind_all(x)
        bind_all(bl[46][1])
        bind_all(bl[51][1])

        def byte(v):
            if v[0] == 'int':
                return ('lit', v[1])
            if v[0] != 'var' or env.get(v[1], (None,))[0] != ('m', ('toIntU', 8)):
                die('a stored value %r is not a literal or a toIntU 8' % (v,))
            a = env[v[1]][1][0]
            if a[0] != 'var' or env.get(a[1], (None,))[0] != ('m', ('trunc', 8, 32)):
                die('%r is not a trunc 8 32' % (a,))
            b = env[a[1]][1][0]
            if b[0] != 'var' or env.get(b[1], (None,))[0] != ('m', ('bin', 'and', 32)) or env[b[1]][1][1] != ('bits', 32, 255):
                die('%r is not an and 255' % (b,))
            x = env[b[1]][1][0]
            if slot_name(x) is not None:
                return ('lo', slot_name(x))
            if (x[0] == 'var' and env.get(x[1], (None,))[0] == ('m', ('chk', 'ashr', 32))
                    and env[x[1]][1][1] == ('bits', 32, 8) and slot_name(env[x[1]][1][0]) is not None):
                return ('hi', slot_name(env[x[1]][1][0]))
            die('the and-255 operand %r is neither a slot nor its ashr 8' % (x,))

        def stores(k):
            out = []

            def walk(o):
                if o[0] == 'letE':
                    walk(o[3])                     # a slot read, or a poison join's probe (its value unused)
                elif o[0] == 'letOp':
                    if o[1] == 'store':
                        _, ofs, v = o[2]           # the region: heap_regions checks it is call
                        c = offq(ofs)
                        if c is None:
                            die('b%d stores at %r, not q + c' % (k, ofs))
                        out.append((c, byte(v)))
                    walk(o[4])
                elif o[0] != 'ite':
                    die('b%d: %s before the jump section' % (k, o[0]))
            walk(guard(k))
            return out

        def heap_regions(k):
            regs = [c for op, c, probe in memops(bl[k][1], {}, []) if op == 'store']
            if set(regs) != {'call'}:
                die('b%d stores into %s, not the heap alone' % (k, sorted(set(regs))))

        def jump_info(k):
            """{target: (q's T text, q's increment)}; refused unless each jump changes q alone."""
            info_, seen = {}, []

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1][0] == 'int':
                        comps, p = [], o[2][2]
                        while isinstance(p, tuple) and p[0] == 'pair':
                            comps.append(p[1])
                            p = p[2]
                        ch = [s for (s, _, _, _), c in zip(slots, comps) if slot_name(c) != s]
                        if ch != ['q']:
                            die('b%d -> %d changes %s, not q alone' % (k, o[2][1][1], ch))
                        qc = comps[[s for s, _, _, _ in slots].index('q')]
                        got = (lean_off(qc), offq(qc))
                        if info_.setdefault(o[2][1][1], got) != got:
                            die('b%d: two jumps to %d with different q' % (k, o[2][1][1]))
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(guard(k))
            return info_

        def udp_test(k):
            """the then-target and else-target of b46's `not[cmp eq slot 0]` tests (one per probe arm), and the slot."""
            found = []

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'ite' and o[1][0] == 'prim' and o[1][1] == 'not':
                        t = o[1][2][0]
                        e = env.get(t[1]) if t[0] == 'var' else None
                        if e is None or e[0] != ('m', ('cmp', 'eq', 32)) or e[1][1] != ('bits', 32, 0) or slot_name(e[1][0]) is None:
                            die('b%d tests %r, not a 32-bit slot against 0' % (k, o[1]))
                        found.append((slot_name(e[1][0]), sorted(set(jumps(o[2], []))), sorted(set(jumps(o[3], [])))))
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(guard(k))
            if len(set(map(repr, found))) != 1:
                die('b%d: the udp tests differ or are missing: %s' % (k, found))
            return found[0]

        for k in (46, 51):
            heap_regions(k)
        s46, s51 = stores(46), stores(51)
        j46, j51 = jump_info(46), jump_info(51)
        if sorted(j46) != [47, 52] or sorted(j51) != [52]:
            die('b46 jumps %s, b51 %s; the lemmas assume [47, 52] and [52]' % (sorted(j46), sorted(j51)))
        if len(set(j46.values())) != 1:
            die('b46 moves q differently to 47 and 52: %s' % j46)
        q46t, n46 = j46[47]
        q51t, K = j51[52]
        if [c for c, _ in s46] != list(range(len(s46))) or n46 != len(s46):
            die('b46 stores at %s and moves q by %d: the lemma assumes appends at q + 0, 1, … and q moved past them' % (
                [c for c, _ in s46], n46))
        if not all(0 <= c < K for c, _ in s51) or len({c for c, _ in s51}) != len(s51):
            die('b51 stores at %s, not distinct cells of the %d-zero suffix' % ([c for c, _ in s51], K))
        u_slot, u_then, u_else = udp_test(46)
        if (u_then, u_else) != ([47], [52]):
            die('b46: udp ≠ 0 jumps %s, = 0 jumps %s; the lemma assumes [47] / [52]' % (u_then, u_else))
        if 'w6137' not in by_slot:
            die('b51\'s precondition names w6137, not a slot of T\'s layout')
        uw = wid[u_slot]
        ub = by_slot[u_slot]
        qp = "q'"

        def spec(bytes_, swap=None):
            """the byte binders' equations and their proofs, from T's stores (`swap`: the mutant's slot, its hi/lo exchanged)."""
            eqs, prfs, names_ = [], [], []
            for _, (kind, x) in bytes_:
                if kind == 'lit':
                    continue
                nm_ = 'b%d' % len(names_)
                names_.append(nm_)
                kk = kind if swap != x else {'hi': 'lo', 'lo': 'hi'}[kind]
                eqs.append('%s = %s.toNat%s %% 256' % (nm_, by_slot[x], ' / 256' if kk == 'hi' else ''))
                prfs.append('(tc_%s _)' % kind)
            return names_, eqs, prfs

        def items(bytes_, names_, lit_sub=None):
            it, i = [], 0
            for c, (kind, x) in bytes_:
                if kind == 'lit':
                    it.append(str(lit_sub.get(c, x) if lit_sub else x))
                else:
                    it.append(names_[i])
                    i += 1
            return it

        sec5 = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
                '(hC hB hL : Int → Int)\n')
        db46 = binders(lambda s, k: k != 'cap' and s != 'q')
        db51 = binders(lambda s, k: k != 'cap' and s not in ('q', 'w6137'))
        w11 = '(BitVec.ofNat 64 %d)' % K
        kind46 = ', '.join('%s %s' % (k_, x) if k_ != 'lit' else str(x) for _, (k_, x) in s46)
        kind51 = ', '.join('q+%d: %s' % (c, ('%s %s' % (k_, x) if k_ != 'lit' else str(x))) for c, (k_, x) in s51)

        def end_lemma(nm, swap=None, noroot=False):
            names_, eqs, prfs = spec(s46, swap)
            it = items(s46, names_)
            dq = n46
            if noroot:
                it = it[1:]
                dq = n46 - 1
            lst = '[' + ', '.join(it) + ']'
            bnd = ' '.join(names_)
            pre = ' → '.join(["q' = q + %d" % dq] + eqs)
            leaf = ' '.join(prfs)

            def cont(t, hyp):
                return (f"(H{t} : ∀ (q' : Int) ({bnd} : Nat), {pre} → {hyp} →\n"
                        f"      {TW} v0 hC hB hL {t} {twv_args({'q': qp})} (put call (P ++ {lst}) g) gB gL)")
            return f'''
/-- Block 46 (`{bl[46][0]}`, the question's tail) from the label output P, |P| = q (the name's root 0 not yet written): T stores
  {kind46} at q + 0, …, each an APPEND past P (put_app_j), so the heap stays exact; then max_udp_size ≠ 0 → 47,
  = 0 → 52, both with q + {n46}; in CPS, each byte named by its spec. -/
theorem {nm} (P : List Nat) (g : Int → Int) (q : Int) (hP : (P.length : Int) = q) (hq0 : 0 ≤ q) (hroom : q + {n46} ≤ (Lc : Int))
    {db46} (gB gL : Int → Int)
    {cont(47, '¬ %s = 0#%d' % (ub, uw))}
    {cont(52, '%s = 0#%d' % (ub, uw))} :
    {TW} v0 hC hB hL 46 {twv_args({'q': 'q'})} (put call P g) gB gL := by
  unfold TWV; refine goWj 46 rfl rfl rfl ?_; vrunVWSPA FatWj_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hu : ¬ {ub} = 0#{uw} := not_dec_true hc
    exact jWj (H47 ({q46t}) {' '.join('_' for _ in names_)} (by omega) {leaf} hu) rfl rfl
  · have hu : {ub} = 0#{uw} := dec_false hc
    exact jWj (H52 ({q46t}) {' '.join('_' for _ in names_)} (by omega) {leaf} hu) rfl rfl
'''

        def opt_lemma(nm, lit_sub=None):
            names_, eqs, prfs = spec(s51)
            cells = ['0'] * K
            for c, it in zip([c for c, _ in s51], items(s51, names_, lit_sub)):
                cells[c] = it
            lst = '[' + ', '.join(cells) + ']'
            bnd = ' '.join(names_)
            pre = ' → '.join(["q' = q + %d" % K] + eqs)
            return f'''
/-- Block 51 (`{bl[51][0]}`, the OPT record) from P followed by the memset's {K} zeros, |P| = q: T stores {kind51}, each INTO
  the suffix (put_set_k), so the heap stays exact; then block 52 with q + {K}; in CPS, each byte named by its spec. -/
theorem {nm} (P : List Nat) (g : Int → Int) (q : Int) (hP : (P.length : Int) = q) (hq0 : 0 ≤ q) (hroom : q + {K} ≤ (Lc : Int))
    {db51} (gB gL : Int → Int)
    (H52 : ∀ (q' : Int) ({bnd} : Nat), {pre} →
      {TW} v0 hC hB hL 52 {twv_args({'w6137': w11, 'q': qp})} (put call (P ++ {lst}) g) gB gL) :
    {TW} v0 hC hB hL 51 {twv_args({'w6137': w11, 'q': 'q'})} (put call (P ++ List.replicate {K} 0) g) gB gL := by
  unfold TWV; refine goWj 51 rfl rfl rfl ?_; vrunVWSPK FatWj_subst
  exact jWj (H52 ({q51t}) {' '.join('_' for _ in names_)} (by omega) {' '.join(prfs)}) rfl rfl
'''
        tools2d = r'''
/-- A 16-bit field's low byte from a 32-bit int, in the stepper's form (blocks 46 and 51; probe bf-747). -/
theorem tc_lo (x : BitVec 32) :
    (BitVec.setWidth WPair.p8_32.lo.n (Bin.and.ap x 255#Width.w32.n)).toNat = x.toNat % 256 := by
  show (BitVec.setWidth 8 (x &&& 255#32)).toNat = x.toNat % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h255]
  omega

/-- Its high byte: T's arithmetic shift, with the msb SET or clear (a negative type or class still gives its byte). -/
theorem tc_hi (x : BitVec 32) :
    (BitVec.setWidth WPair.p8_32.lo.n
      (Bin.and.ap (x.sshiftRight (8#Width.w32.n).toNat) 255#Width.w32.n)).toNat = x.toNat / 256 % 256 := by
  show (BitVec.setWidth 8 ((x.sshiftRight 8) &&& 255#32)).toNat = x.toNat / 256 % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  have hx := x.isLt
  cases hm : x.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false hm]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
    omega
  · rw [BitVec.sshiftRight_eq_of_msb_true hm]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
    omega

/-- A store just past P appends to it (block 46). -/
theorem put_app_j (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (n : Nat) (hj : j = P.length) :
    Function.update (put ua P g) (ua + j) (n : Int) = put ua (P ++ [n]) g := by
  rw [put_snoc ua P g n (t := j) hj.symm]

/-- The same for an Int value not written as a cast (T's literal store `0`). -/
theorem put_app_jI (ua : Int) (P : List Nat) (g : Int → Int) (j v : Int) (hv : 0 ≤ v) (hj : j = P.length) :
    Function.update (put ua P g) (ua + j) v = put ua (P ++ [v.toNat]) g := by
  have h := put_app_j ua P g j v.toNat hj
  rw [Int.toNat_of_nonneg hv] at h
  exact h

/-- A store into the suffix L of `P ++ L`, at |P| + k (block 51; probe 11, bf-751). -/
theorem put_set_k (ua : Int) (P L : List Nat) (g : Int → Int) (t k : Int) (n : Nat) (ht : t = P.length) (hk0 : 0 ≤ k)
    (hkl : k < L.length) :
    Function.update (put ua (P ++ L) g) (ua + (t + k)) (n : Int) = put ua (P ++ L.set k.toNat n) g := by
  have h := put_set_j ua (P ++ L) g (t + k) n (by omega) (by simp only [List.length_append]; omega)
  rw [h]
  congr 1
  have hk : (t + k).toNat = P.length + k.toNat := by omega
  rw [hk, List.set_append_right _ _ (by omega)]
  congr 2
  omega

/-- The same for an Int value not written as a cast (T's literal stores `0`, `41`). -/
theorem put_set_kI (ua : Int) (P L : List Nat) (g : Int → Int) (t k v : Int) (hv : 0 ≤ v) (ht : t = P.length)
    (hk0 : 0 ≤ k) (hkl : k < L.length) :
    Function.update (put ua (P ++ L) g) (ua + (t + k)) v = put ua (P ++ L.set k.toNat v.toNat) g := by
  have h := put_set_k ua P L g t k v.toNat ht hk0 hkl
  rw [Int.toNat_of_nonneg hv] at h
  exact h

/-- vfoldP with appends (block 46, probe 10, bf-750): a store at |P| appends; the list stays right-associated, so the next
  store's length is read by simp. -/
macro "vfoldA" : tactic => `(tactic| simp (disch := first | omega | (simp only [List.length_append, List.length_cons, List.length_nil]; omega) | simp) only [Brownfield.WJ.put_set_j,
  Brownfield.WJ.put_set_jI, Brownfield.WJ.put_get_j, Brownfield.WJ.put_app_j, Brownfield.WJ.put_app_jI, Int.toNat_natCast,
  List.set_cons_zero, List.set_cons_succ, List.getD_cons_zero, List.getD_cons_succ, List.append_assoc, List.cons_append,
  List.nil_append, Int.reduceAdd, Int.reduceToNat])

/-- The fold into a suffix (block 51, probe 11, bf-751): Int.add_assoc takes T's `q + 1 + 0` to `q + 1`, so put_set_k reads
  t = q and k = 1; the suffix's replicate is unfolded so List.set computes. -/
macro "vfoldK" : tactic => `(tactic| simp (disch := first | omega | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_set]; omega) | simp) only [Brownfield.WJ.put_set_k,
  Brownfield.WJ.put_set_kI, Int.add_assoc, Int.reduceAdd, Int.reduceToNat, Int.toNat_natCast, List.replicate_succ,
  List.replicate_zero, List.set_cons_zero, List.set_cons_succ])

syntax "vrunVWSPA " ident : tactic
macro_rules
  | `(tactic| vrunVWSPA $h) => `(tactic| ((try vnorm $h); repeat (any_goals (first | (vstepVWSP $h; try vnorm $h) | vfoldA))))

syntax "vrunVWSPK " ident : tactic
macro_rules
  | `(tactic| vrunVWSPK $h) => `(tactic| ((try vnorm $h); repeat (any_goals (first | (vstepVWSP $h; try vnorm $h) | vfoldK))))
'''
        g9 = ('/-\n  STATUS-vir row 792 S3c-2d (PREDICTIONS-CARES-WHOLE-S3C-2D; GENERATED by tools/mk_cares_whole_s1.py --s3c2d, do '
              'not edit): the\n  whole\'s block 46 (the question\'s tail, appended past the label output) and block 51 (the OPT '
              'record, into the memset\'s\n  zeros), each in CPS with an exact heap.\n-/\nimport Brownfield.GreenCaresWholeJS3c2a\n\n'
              'namespace Brownfield.WJ\nopen VIRC VIRL1 VIRL2\nopen Brownfield.SL (not_dec_true)\n'
              'open Brownfield.SU (put put_snoc dec_false)\n' + tools2d + '\n' + sec5
              + end_lemma('endW') + opt_lemma('optW') + '\nend\n\nend Brownfield.WJ\n\n'
              + ''.join('#print axioms Brownfield.WJ.%s\n' % a for a in (
                  'tc_lo', 'tc_hi', 'put_app_j', 'put_app_jI', 'put_set_k', 'put_set_kI', 'endW', 'optW')))
        first_pair = [x for _, (k_, x) in s46 if k_ != 'lit'][0]
        lit51 = [c for c, (k_, x) in s51 if k_ == 'lit' and x != 0]
        if len(lit51) != 1:
            die('b51 stores %d nonzero literals; the red file\'s optW_type assumes one (the OPT type)' % len(lit51))
        r9 = ('/-\n  STATUS-vir row 792 S3c-2d (PREDICTIONS-CARES-WHOLE-S3C-2D; GENERATED by tools/mk_cares_whole_s1.py --s3c2d, do '
              'not edit): the\n  RED file: endW_type (the type stored little-endian), endW_root (no root 0, q + 4) and optW_type '
              '(the OPT type claimed\n  one more than T stores).\n-/\nimport Brownfield.GreenCaresWholeJS3c2d\n\n'
              'namespace Brownfield.WJR9\nopen VIRC VIRL1 VIRL2\nopen Brownfield.WJ (TWV goWj jWj FatWj_subst tc_lo tc_hi)\n'
              'open Brownfield.SL (not_dec_true)\nopen Brownfield.SU (put dec_false)\n\n' + sec5
              + end_lemma('endW_type', swap=first_pair) + end_lemma('endW_root', noroot=True)
              + opt_lemma('optW_type', lit_sub={lit51[0]: dict(s51)[lit51[0]][1] + 1}) + '\nend\n\nend Brownfield.WJR9\n')
        for fn_, txt in (('GreenCaresWholeJS3c2d.lean', g9), ('GreenCaresWholeJS3c2dRed.lean', r9)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS3c2d.lean, GreenCaresWholeJS3c2dRed.lean: b46 stores %s, q +%d to %s; udp test on %s; '
              'b51 stores %s into %d zeros, q +%d' % (s46, n46, sorted(j46), u_slot, s51, K, K))
        return 0
    if '--s3c2c' in argv[2:]:
        # row 792 S3c-2c (PREDICTIONS-CARES-WHOLE-S3C-2C): b0 (the entry: *buflenp := 0, *bufp := NULL, the initial state) and
        # b5 (ENOMEM: retval := 15, then the return), in CPS. b0's jump state is READ from T's tuple: each component is a slot
        # (its binder), a 0 constant (`BitVec.ofNat w 0` or `0`), or refused.
        if sorted(set(jumps(bl[0][1], []))) != [1] or sorted(set(jumps(bl[5][1], []))) != [55]:
            die('b0 / b5 jump %s / %s, not [1] / [55]' % (jumps(bl[0][1], []), jumps(bl[5][1], [])))
        m0 = [(op, c) for op, c, probe in memops(bl[0][1], {}, []) if not probe]
        if m0 != [('store', 'buflenp'), ('store', 'bufp')]:
            die('b0 memory %s, not the two out-cell stores' % m0)

        def jtup(k, t):
            found = []

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1] == ('int', t):
                        comps, p = [], o[2][2]
                        while isinstance(p, tuple) and p[0] == 'pair':
                            comps.append(p[1])
                            p = p[2]
                        found.append(comps)
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(bl[k][1])
            if len(found) != 1:
                die('b%d: %d jumps to %d' % (k, len(found), t))
            return found[0]
        by_slot = {s: b for s, b, _, _ in slots}
        o1 = {}
        for (s, b, k, w), c in zip(slots, jtup(0, 1)):
            nm_ = slot_name(c)
            if nm_ == s:
                continue
            if nm_ is not None and k != 'cap':
                o1[s] = by_slot[nm_]
            elif c == ('bits', w, 0):
                o1[s] = '(BitVec.ofNat %d 0)' % w
            elif c == ('int', 0):
                o1[s] = '0'
            else:
                die('b0 -> 1 sets %s to %r: neither a slot nor a zero' % (s, c))
        o55 = {}
        for (s, b, k, w), c in zip(slots, jtup(5, 55)):
            if slot_name(c) == s:
                continue
            if s == 'retval' and c == ('bits', 32, 15):
                o55[s] = '15#32'
            else:
                die('b5 -> 55 sets %s to %r: the lemma assumes retval := 15 alone' % (s, c))
        if list(o55) != ['retval']:
            die('b5 does not set retval')
        sec4 = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
                '(hC hB hL : Int → Int)\n')

        def w0(nm, cellv):
            return f'''
/-- Block 0 (`{bl[0][0]}`): *buflenp := 0 (region 4), *bufp := NULL (region 3, the int tag 0), then block 1 with T's initial
  state: {', '.join('%s := %s' % kv for kv in o1.items())}; in CPS, both cells exact. -/
theorem {nm} {nc_bind} (gC gB gL : Int → Int)
    (H1 : {TW} v0 hC hB hL 1 {twv_args(o1)} gC (Function.update gB (bufp + 0) {cellv})
      (Function.update gL (buflenp + 0) 0)) :
    {TW} v0 hC hB hL 0 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 0 rfl rfl rfl ?_; vrunVW FatWj_subst
  exact jWj H1 rfl rfl
'''
        w5 = f'''
/-- Block 5 (`{bl[5][0]}`, the allocation failed): retval := 15 (ARES_ENOMEM), then block 55; in CPS. -/
theorem w5W {nc_bind} (gC gB gL : Int → Int)
    (H55 : {TW} v0 hC hB hL 55 {twv_args(o55)} gC gB gL) :
    {TW} v0 hC hB hL 5 {twv_args()} gC gB gL := by
  unfold TWV; refine goWj 5 rfl rfl rfl ?_; vrunVW FatWj_subst
  exact jWj H55 rfl rfl
'''
        g8 = ('/-\n  STATUS-vir row 792 S3c-2c (PREDICTIONS-CARES-WHOLE-S3C-2C; GENERATED by tools/mk_cares_whole_s1.py --s3c2c, do '
              'not edit): the\n  whole\'s entry block (both out-cells, exact; the initial state read from T) and its ENOMEM '
              'block, in CPS.\n-/\nimport Brownfield.GreenCaresWholeJ\n\nnamespace Brownfield.WJ\nopen VIRC VIRL1 VIRL2\n\n'
              + sec4 + w0('w0W', '0') + w5 + '\nend\n\nend Brownfield.WJ\n\n'
              + ''.join('#print axioms Brownfield.WJ.%s\n' % a for a in ('w0W', 'w5W')))
        r8 = ('/-\n  STATUS-vir row 792 S3c-2c (PREDICTIONS-CARES-WHOLE-S3C-2C; GENERATED by tools/mk_cares_whole_s1.py --s3c2c, do '
              'not edit): the\n  RED file: w0W_cell1 (claims *bufp := 1 at the entry).\n-/\n'
              'import Brownfield.GreenCaresWholeJS3c2c\n\nnamespace Brownfield.WJR8\nopen VIRC VIRL1 VIRL2\n'
              'open Brownfield.WJ (TWV goWj jWj FatWj_subst)\n\n' + sec4 + w0('w0W_cell1', '1') + '\nend\n\nend Brownfield.WJR8\n')
        for fn_, txt in (('GreenCaresWholeJS3c2c.lean', g8), ('GreenCaresWholeJS3c2cRed.lean', r8)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS3c2c.lean, GreenCaresWholeJS3c2cRed.lean: b0 -> 1 sets %s; b5 -> 55 sets %s' % (o1, o55))
        return 0
    if '--s3c2b' in argv[2:]:
        # row 792 S3c-2b (PREDICTIONS-CARES-WHOLE-S3C-2B): blocks 15-18, the "." name test (W5) and q + 12, as ONE lemma dotW in
        # CPS: the heap passes through (b18 only probes it), name.addr becomes 1 exactly when name is "." (46 then 0), else 0,
        # and q becomes 12. Shapes read from T and refused otherwise.
        want_j = {15: [16, 18], 16: [17, 18], 17: [18], 18: [19]}
        for k, js in want_j.items():
            gj = sorted(set(jumps(bl[k][1], [])))
            if gj != js:
                die('b%d jumps %s, dotW assumes %s' % (k, gj, js))

        def chg2(k, t):
            out = set()

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1] == ('int', t):
                        comps, p = [], o[2][2]
                        while isinstance(p, tuple) and p[0] == 'pair':
                            comps.append(p[1])
                            p = p[2]
                        out.update(s for (s, _, _, _), c in zip(slots, comps) if slot_name(c) != s)
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(bl[k][1])
            return sorted(out)
        expect = {(15, 16): [], (15, 18): [], (16, 17): [], (16, 18): [], (17, 18): ['name.addr'], (18, 19): ['q']}
        for (k, t), ch in expect.items():
            if chg2(k, t) != ch:
                die('b%d -> %d changes %s, dotW assumes %s' % (k, t, chg2(k, t), ch))
        for key in ('name.addr', 'q'):
            if key not in [s for s, _, _, _ in slots]:
                die('dotW names %s, not a slot of T\'s layout' % key)
        db = binders(lambda s, k: k != 'cap' and s not in ('name.addr', 'q'))
        sec3 = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
                '(hC hB hL : Int → Int)\n')

        def dot(nm, mdot, with_bytes=True):
            facts = ('''  have hb0 : 0 ≤ fn (name + 0) ∧ fn (name + 0) ≤ 255 := hbyte 0 (le_refl 0) (by omega)
  have hb0' : 0 ≤ fn (name + (0 + 0)) ∧ fn (name + (0 + 0)) ≤ 255 := by simpa only [Int.add_zero] using hb0
  -- bf-740: the poison join's simp takes `name + (0 + 0)` all the way to `name`
  have hb0n : 0 ≤ fn name ∧ fn name ≤ 255 := by simpa only [Int.add_zero] using hb0
''' if with_bytes else '')
            facts1 = ('''    have hb1 : 0 ≤ fn (name + 1) ∧ fn (name + 1) ≤ 255 := hbyte 1 (by omega) (hLn h46)
    have hb1' : 0 ≤ fn (name + (0 + 1)) ∧ fn (name + (0 + 1)) ≤ 255 := by simpa only [Int.zero_add] using hb1
''' if with_bytes else '')
            return f'''
/-- Blocks 15–18 (W5, the "." name; then q + 12): name.addr becomes 1 exactly when the name is "." (byte 46, then 0), else 0;
  q becomes 12; the heap passes through (block 18 only probes it); in CPS. -/
theorem {nm} {db} (G gB gL : Int → Int) (hroom : 12 ≤ (Lc : Int)) (hL0 : 0 < (Ln : Int))
    (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (hLn : byt name fn 0 = 46 → 1 < (Ln : Int))
    (H19 : ∀ m : Int, (m = {mdot} ∧ byt name fn 0 = 46 ∧ BitVec.ofInt 8 (fn (name + 1)) = 0) ∨
        (m = 0 ∧ ¬ (byt name fn 0 = 46 ∧ BitVec.ofInt 8 (fn (name + 1)) = 0)) →
      {TW} v0 hC hB hL 19 {twv_args({'name.addr': 'm', 'q': '12'})} G gB gL) :
    {TW} v0 hC hB hL 15 {twv_args({'name.addr': '0', 'q': '0'})} G gB gL := by
{facts}  unfold TWV; refine goWj 15 rfl rfl rfl ?_; vrunVWSP FatWj_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · -- name[0] = '.': block 16 reads name[1]
    have h46 : byt name fn 0 = 46 := by
      have h := of_decide_eq_true ((rd_dot _).symm.trans hc)
      simpa only [byt, Int.add_zero, Width.n] using h
{facts1}    refine goWj 16 rfl rfl rfl ?_; vrunVWSP FatWj_subst
    refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
    · -- name[1] = 0: the name is ".", so block 17 moves name past it, then block 18
      have hz : BitVec.ofInt 8 (fn (name + 1)) = 0 := by
        have h := sext8_eq (of_decide_eq_true hc2)
        simpa only [Int.zero_add, Width.n] using h
      refine goWj 17 rfl rfl rfl ?_; vrunVWSP FatWj_subst
      refine goWj 18 rfl rfl rfl ?_; vrunVWSP FatWj_subst
      exact jWj (H19 _ (Or.inl ⟨rfl, h46, hz⟩)) rfl rfl
    · have hnz : ¬ BitVec.ofInt 8 (fn (name + 1)) = 0 := by
        have h := sext8_ne (not_dec_true' hc2)
        simpa only [Int.zero_add, Width.n] using h
      refine goWj 18 rfl rfl rfl ?_; vrunVWSP FatWj_subst
      exact jWj (H19 _ (Or.inr ⟨rfl, fun h => hnz h.2⟩)) rfl rfl
  · -- name[0] ≠ '.': block 18
    have hn46 : ¬ byt name fn 0 = 46 := by
      have h := of_decide_eq_false ((rd_dot _).symm.trans hc)
      simpa only [byt, Int.add_zero, Width.n] using h
    refine goWj 18 rfl rfl rfl ?_; vrunVWSP FatWj_subst
    exact jWj (H19 _ (Or.inr ⟨rfl, fun h => hn46 h.1⟩)) rfl rfl
'''
        helper = '''
/-- `decide p = false` as `¬ p`, in the form sext8_ne takes (a false `Cmp.eq.ap` test). -/
theorem not_dec_true' {p : Prop} [Decidable p] (h : decide p = false) : ¬ p := of_decide_eq_false h
'''
        g7 = ('/-\n  STATUS-vir row 792 S3c-2b (PREDICTIONS-CARES-WHOLE-S3C-2B; GENERATED by tools/mk_cares_whole_s1.py --s3c2b, do '
              'not edit): the\n  whole\'s blocks 15–18 (W5\'s "." name, then q + 12) as ONE lemma dotW in CPS, the heap passed '
              'through.\n-/\nimport Brownfield.GreenCaresWholeJS3c2a\nimport Brownfield.GreenCaresV1\n\n'
              'namespace Brownfield.WJ\nopen VIRC VIRL1 VIRL2\nopen Brownfield.SL (NoZ sext8_ne sext8_eq not_dec_true)\n'
              'open Brownfield.SU (put byt dec_false)\nopen Brownfield.CS (rd_dot)\n' + helper + '\n' + sec3
              + dot('dotW', '1') + '\nend\n\nend Brownfield.WJ\n\n'
              + ''.join('#print axioms Brownfield.WJ.%s\n' % a for a in ("not_dec_true'", 'dotW')))
        r7 = ('/-\n  STATUS-vir row 792 S3c-2b (PREDICTIONS-CARES-WHOLE-S3C-2B; GENERATED by tools/mk_cares_whole_s1.py --s3c2b, do '
              'not edit): the\n  RED file: dotW_m2 (the "." case claims name.addr = 2) and dotW_nobyte (no byte facts: the '
              'stepper stops at\n  block 15\'s poison join).\n-/\nimport Brownfield.GreenCaresWholeJS3c2b\n\n'
              'namespace Brownfield.WJR7\nopen VIRC VIRL1 VIRL2\nopen Brownfield.WJ (TWV goWj jWj FatWj_subst not_dec_true\')\n'
              'open Brownfield.SL (NoZ sext8_ne sext8_eq not_dec_true)\nopen Brownfield.SU (put byt dec_false)\n'
              'open Brownfield.CS (rd_dot)\n\n' + sec3
              + dot('dotW_m2', '2') + dot('dotW_nobyte', '1', with_bytes=False) + '\nend\n\nend Brownfield.WJR7\n')
        for fn_, txt in (('GreenCaresWholeJS3c2b.lean', g7), ('GreenCaresWholeJS3c2bRed.lean', r7)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS3c2b.lean, GreenCaresWholeJS3c2bRed.lean: b15-b18 jumps %s; changes %s' % (
            want_j, {'%d->%d' % kt: v for kt, v in expect.items() if v}))
        return 0
    if '--s3c2a' in argv[2:]:
        # row 792 S3c-2a (PREDICTIONS-CARES-WHOLE-S3C-2A): the HEADER blocks b10-b14 as ONE lemma with an EXACT heap. The stepper
        # leaves Function.update chains; `vfoldP` folds each store back into `put` (put_set_j / put_set_jI) and reads a load
        # (put_get_j) at every stop, and `vrunVWSP` alternates the two. Shapes read from T and refused otherwise: b10 -> {11, 12}
        # on rd.addr, b11 and b12 -> 13, b13 -> {14, 15} on max_udp_size.addr, b14 -> 15, no slot changed by any of the jumps.
        def jt(k):
            return sorted(set(jumps(bl[k][1], [])))
        want_j = {10: [11, 12], 11: [13], 12: [13], 13: [14, 15], 14: [15]}
        for k, js in want_j.items():
            if jt(k) != js:
                die('b%d jumps %s, the header lemma assumes %s' % (k, jt(k), js))

        def unchanged(k, t):
            found = []

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1] == ('int', t):
                        comps, p = [], o[2][2]
                        while isinstance(p, tuple) and p[0] == 'pair':
                            comps.append(p[1])
                            p = p[2]
                        found.append(all(slot_name(c) == s for (s, _, _, _), c in zip(slots, comps)))
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(bl[k][1])
            return found and all(found)
        for k, js in want_j.items():
            for t in js:
                if not unchanged(k, t):
                    die('b%d -> %d changes a slot: the header lemma assumes none' % (k, t))
        hb = binders(lambda s, k: k != 'cap' and s != 'q')
        over0 = {'q': '0'}
        tools = '''
/-- A store into a cell P already holds (q + k folded into one offset j, so it matches before or after simp adds them). -/
theorem put_set_j (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (n : Nat) (h0 : 0 ≤ j) (hl : j < P.length) :
    Function.update (put ua P g) (ua + j) (n : Int) = put ua (P.set j.toNat n) g := by
  funext a
  by_cases ha : a = ua + j
  · subst ha
    rw [Function.update_self]
    simp only [put, List.length_set]
    rw [if_pos (by omega)]
    have hk : (ua + j - ua).toNat = j.toNat := by omega
    rw [hk, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    simp
  · rw [Function.update_of_ne ha]
    simp only [put, List.length_set]
    by_cases h1 : ua ≤ a ∧ a < ua + P.length
    · rw [if_pos h1, if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (by omega)]
    · rw [if_neg h1, if_neg h1]

/-- The same for an Int value that is not written as a cast (T's literal stores `0`, `1`). -/
theorem put_set_jI (ua : Int) (P : List Nat) (g : Int → Int) (j v : Int) (hv : 0 ≤ v) (h0 : 0 ≤ j) (hl : j < P.length) :
    Function.update (put ua P g) (ua + j) v = put ua (P.set j.toNat v.toNat) g := by
  have h := put_set_j ua P g j v.toNat h0 hl
  rw [Int.toNat_of_nonneg hv] at h
  exact h

/-- A read of a cell P holds. -/
theorem put_get_j (ua : Int) (P : List Nat) (g : Int → Int) (j : Int) (h0 : 0 ≤ j) (hl : j < P.length) :
    put ua P g (ua + j) = ((P.getD j.toNat 0 : Nat) : Int) := by
  simp only [put]
  rw [if_pos (by omega)]
  have hk : (ua + j - ua).toNat = j.toNat := by omega
  rw [hk]

/-- The QID's low byte, in the stepper's form (block 10). -/
theorem qid_lo (x : BitVec 16) :
    (BitVec.setWidth WPair.p8_32.lo.n (Bin.and.ap (BitVec.setWidth WPair.p16_32.hi.n x) 255#Width.w32.n)).toNat
      = x.toNat % 256 := by
  show (BitVec.setWidth 8 ((BitVec.setWidth 32 x) &&& 255#32)).toNat = x.toNat % 256
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h255]
  have hx := x.isLt
  omega

/-- The QID's high byte, in the stepper's form (block 10): an arithmetic shift of a clear msb is a logical one. -/
theorem qid_hi (x : BitVec 16) :
    (BitVec.setWidth WPair.p8_32.lo.n
      (Bin.and.ap ((BitVec.setWidth WPair.p16_32.hi.n x).sshiftRight (8#Width.w32.n).toNat) 255#Width.w32.n)).toNat
      = x.toNat / 256 % 256 := by
  show (BitVec.setWidth 8 (((BitVec.setWidth 32 x).sshiftRight 8) &&& 255#32)).toNat = x.toNat / 256 % 256
  have hm : (BitVec.setWidth 32 x).msb = false := by
    simp [BitVec.msb_setWidth]
  rw [BitVec.sshiftRight_eq_of_msb_false hm]
  have h255 : ∀ y : Nat, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.reducePow,
    Nat.reduceMod, h255, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  omega

/-- Fold the stepper's stores into `put` and read its loads (probe 5, bf-725). -/
macro "vfoldP" : tactic => `(tactic| simp (disch := first | omega | simp) only [Brownfield.WJ.put_set_j,
  Brownfield.WJ.put_set_jI, Brownfield.WJ.put_get_j, Int.toNat_natCast, List.set_cons_zero, List.set_cons_succ,
  List.getD_cons_zero, List.getD_cons_succ, Int.reduceAdd, Int.reduceToNat])

/-- A stored byte is at most 255 (bf-728: block 11 reads back the byte block 10 stored, a `setWidth 8 … .toNat`, and the
  poison join's discharge could not bound it). -/
theorem byte8_le (y : BitVec WPair.p8_32.lo.n) : ((y.toNat : Nat) : Int) ≤ 255 := by
  have h : y.toNat < 256 := y.isLt
  omega

/-- The same at the literal width 8: the discharge's simp unfolds `WPair.p8_32.lo.n` first (probe 7, bf-733). -/
theorem byte8_le8 (y : BitVec 8) : ((y.toNat : Nat) : Int) ≤ 255 := by
  have h : y.toNat < 256 := y.isLt
  omega

syntax "vstepVWSP " ident : tactic
macro_rules
  | `(tactic| vstepVWSP $h) => `(tactic| first
      | vstepVWS $h
      | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, WPair.lo, WPair.hi, Width.n] <;> first | vomega | exact Brownfield.WJ.byte8_le8 _)))

syntax "vrunVWSP " ident : tactic
macro_rules
  | `(tactic| vrunVWSP $h) => `(tactic| ((try vnorm $h); repeat (any_goals (first | (vstepVWSP $h; try vnorm $h) | vfoldP))))
'''
        L12 = '[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]'

        def hdr(nm, rd_b, udp_b, hi, lo):
            """rd_b / udp_b: the bytes the continuation claims; hi / lo: the QID bytes, in order (a mutant swaps them)."""
            return f'''
/-- The HEADER (blocks 10–14) from 12 zero bytes at q = 0: the QID (big-endian), the RD bit, QDCOUNT 1 and ARCOUNT 1 iff
  max_udp_size ≠ 0, each block's stores folded back into `put`; in CPS, the two value bytes named by their spec. -/
theorem {nm} {hb} (g gB gL : Int → Int) (hroom : 12 ≤ (Lc : Int))
    (H15 : ∀ b0 b1 b2 b11 : Nat, b0 = {hi} → b1 = {lo} → b2 = {rd_b} → b11 = {udp_b} →
      {TW} v0 hC hB hL 15 {twv_args(over0)}
        (put call [b0, b1, b2, 0, 0, 1, 0, 0, 0, 0, 0, b11] g) gB gL) :
    {TW} v0 hC hB hL 10 {twv_args(over0)} (put call {L12} g) gB gL := by
  unfold TWV; refine goWj 10 rfl rfl rfl ?_; vrunVWSP FatWj_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · -- rd ≠ 0: block 11 sets the RD bit
    have hrd : ¬ s_rd_addr = 0#32 := not_dec_true hc
    refine goWj 11 rfl rfl rfl ?_; vrunVWSP FatWj_subst
    refine goWj 13 rfl rfl rfl ?_; vrunVWSP FatWj_subst
    refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
    · have hu : ¬ s_max_udp_size_addr = 0#32 := not_dec_true hc2
      refine goWj 14 rfl rfl rfl ?_; vrunVWSP FatWj_subst
      exact jWj (H15 _ _ _ _ (qid_hi _) (qid_lo _) (by rw [if_neg hrd]; try decide) (by rw [if_neg hu]; try decide)) rfl rfl
    · have hu : s_max_udp_size_addr = 0#32 := dec_false hc2
      exact jWj (H15 _ _ _ _ (qid_hi _) (qid_lo _) (by rw [if_neg hrd]; try decide) (by rw [if_pos hu])) rfl rfl
  · -- rd = 0: block 12 leaves it clear
    have hrd : s_rd_addr = 0#32 := dec_false hc
    refine goWj 12 rfl rfl rfl ?_; vrunVWSP FatWj_subst
    refine goWj 13 rfl rfl rfl ?_; vrunVWSP FatWj_subst
    refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
    · have hu : ¬ s_max_udp_size_addr = 0#32 := not_dec_true hc2
      refine goWj 14 rfl rfl rfl ?_; vrunVWSP FatWj_subst
      exact jWj (H15 _ _ _ _ (qid_hi _) (qid_lo _) (by rw [if_pos hrd]; try decide) (by rw [if_neg hu]; try decide)) rfl rfl
    · have hu : s_max_udp_size_addr = 0#32 := dec_false hc2
      exact jWj (H15 _ _ _ _ (qid_hi _) (qid_lo _) (by rw [if_pos hrd]; try decide) (by rw [if_pos hu])) rfl rfl
'''
        HI, LO = 's_id_addr.toNat / 256 % 256', 's_id_addr.toNat % 256'
        RD = '(if s_rd_addr = 0#32 then 0 else 1)'
        UDP = '(if s_max_udp_size_addr = 0#32 then 0 else 1)'
        sec2 = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
                '(hC hB hL : Int → Int)\n')
        g6 = ('/-\n  STATUS-vir row 792 S3c-2a (PREDICTIONS-CARES-WHOLE-S3C-2A; GENERATED by tools/mk_cares_whole_s1.py --s3c2a, do '
              'not edit): the\n  whole\'s HEADER, blocks 10–14, as ONE lemma with an EXACT heap: each stepper stop\'s stores '
              'folded back into\n  `put` (vfoldP), so the continuation at block 15 holds the 12 header bytes by name.\n-/\n'
              'import Brownfield.GreenCaresWholeJS3c1\nimport Brownfield.S2B.StepS   -- bf-726: vrunVWS lives here\n\n'
              'namespace Brownfield.WJ\nopen VIRC VIRL1 VIRL2\n'
              'open Brownfield.SL (not_dec_true)\nopen Brownfield.SU (put dec_false)\n'
              + tools + '\n' + sec2 + hdr('hdrW', RD, UDP, HI, LO)
              + '\nend\n\nend Brownfield.WJ\n\n'
              + ''.join('#print axioms Brownfield.WJ.%s\n' % a for a in (
                  'put_set_j', 'put_set_jI', 'put_get_j', 'qid_lo', 'qid_hi', 'byte8_le', 'byte8_le8', 'hdrW')))
        r6 = ('/-\n  STATUS-vir row 792 S3c-2a (PREDICTIONS-CARES-WHOLE-S3C-2A; GENERATED by tools/mk_cares_whole_s1.py --s3c2a, do '
              'not edit): the\n  RED file, two statement mutants of hdrW: the RD byte inverted (hdrW_rd) and the QID bytes '
              'swapped (hdrW_qid).\n-/\nimport Brownfield.GreenCaresWholeJS3c2a\n\nnamespace Brownfield.WJR6\n'
              'open VIRC VIRL1 VIRL2\nopen Brownfield.WJ (TWV goWj jWj FatWj_subst qid_hi qid_lo)\n'
              'open Brownfield.SL (not_dec_true)\nopen Brownfield.SU (put dec_false)\n\n' + sec2
              + hdr('hdrW_rd', '(if s_rd_addr = 0#32 then 1 else 0)', UDP, HI, LO)
              + hdr('hdrW_qid', RD, UDP, LO, HI)
              + '\nend\n\nend Brownfield.WJR6\n')
        for fn_, txt in (('GreenCaresWholeJS3c2a.lean', g6), ('GreenCaresWholeJS3c2aRed.lean', r6)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS3c2a.lean, GreenCaresWholeJS3c2aRed.lean: header b10-b14 jumps %s, no slot changed' % (
            want_j,))
        return 0
    if '--s3c1' in argv[2:]:
        # row 792 S3c-1 (PREDICTIONS-CARES-WHOLE-S3C-1): the whole's three LOOPS, each read from T and refused unless it is the
        # shape its lemma assumes: strlen b1-b3 (exit b4); the header memset b6-b9 (exit b10) and the OPT memset b47-b50 (exit
        # b51) from ONE template whose tags, counter slot and count are read from T; b6 and b47 (the counters' zeroing) in CPS.
        def jtuple(k, t):
            """The state tuple of block k's jump to t (one such jump, refused otherwise)."""
            found = []

            def walk(o):
                if isinstance(o, tuple) and o:
                    if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1] == ('int', t):
                        comps, p = [], o[2][2]
                        while isinstance(p, tuple) and p[0] == 'pair':
                            comps.append(p[1])
                            p = p[2]
                        found.append(comps)
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(bl[k][1])
            if len(found) != 1:
                die('b%d has %d jumps to %d, not one' % (k, len(found), t))
            return found[0]

        def chg(k, t):
            """{slot: component} for every slot block k's jump to t changes."""
            return {s: c for (s, _, _, _), c in zip(slots, jtuple(k, t)) if slot_name(c) != s}

        def ults(k):
            out = []

            def walk(o):
                if isinstance(o, tuple) and o:
                    if (o[0] == 'letOp' and isinstance(o[1], tuple) and o[1][0] == 'm' and isinstance(o[1][1], tuple)
                            and o[1][1][:2] == ('cmp', 'ult')):
                        out.append((slot_name(o[2][0]), o[2][1]))
                    for x in o:
                        walk(x)
                elif isinstance(o, list):
                    for x in o:
                        walk(x)
            walk(bl[k][1])
            return out

        def shape(k, js, ms):
            gj = sorted(set(jumps(bl[k][1], [])))
            gm = [(op, c) for op, c, probe in memops(bl[k][1], {}, []) if not probe]
            if gj != js or gm != ms:
                die('b%d: jumps %s and memory %s, the loop lemma assumes %s and %s' % (k, gj, gm, js, ms))

        # strlen: b1 loads name (with its poison join) and leaves for 2 or 4; b2 -> 3; b3 counts len and returns to 1
        shape(1, [2, 4], [('load', 'name')])
        shape(2, [3], [])
        shape(3, [1], [])
        if list(chg(3, 1)) != ['len'] or chg(1, 2) or chg(1, 4) or chg(2, 3):
            die('the strlen loop changes %s / %s / %s / %s, not len at b3 alone' % (chg(3, 1), chg(1, 2), chg(1, 4), chg(2, 3)))

        def mloop(z, c):
            """The memset whose zeroing block is z and whose test block is c = z + 1: (body, inc, exit, counter slot, K, the
            slots z sets, each to a zero constant)."""
            b, i_ = c + 1, c + 2
            js = sorted(set(jumps(bl[c][1], [])))
            if len(js) != 2 or js[0] != b:
                die('b%d jumps %s: not the body %d then an exit' % (c, js, b))
            x = js[1]
            shape(z, [c], [])
            shape(c, [b, x], [])
            shape(b, [i_], [('store', 'call')])
            shape(i_, [c], [])
            u = ults(c)
            if len(u) != 1 or u[0][1][0] != 'bits' or u[0][1][1] != 64:
                die('b%d: its ult tests %s, not one `ctr <u K` at 64 bits' % (c, u))
            ctr, K = u[0][0], u[0][1][2]
            if list(chg(i_, c)) != [ctr] or chg(c, b) or chg(c, x) or chg(b, i_):
                die('the memset at b%d changes %s at b%d, not its counter %s alone' % (c, chg(i_, c), i_, ctr))
            zs = chg(z, c)
            if ctr not in zs or any(v not in (('bits', 64, 0), ('int', 0)) for v in zs.values()):
                die('b%d sets %s, not the counter %s (and offsets) to 0' % (z, zs, ctr))
            return b, i_, x, ctr, K, sorted(zs, key=[s for s, _, _, _ in slots].index)

        H = mloop(6, 7)
        O = mloop(47, 48)
        if H[3:5] != ('w6', 12) or O[3:5] != ('w6137', 11) or H[5] != ['w6', 'q'] or O[5] != ['w6137']:
            die('the memsets read %s / %s: not w6 x 12 (q := 0) and w6137 x 11' % (H, O))
        sec = ('section\nvariable (' + ' '.join(REGION_ORDER) + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
               '(hC hB hL : Int → Int)\n')
        S10 = '%s Ln Lc fn v0 hC hB hL' % reg_b    # the section's ten, by position

        def nb(excl):
            return binders(lambda s, k: k != 'cap' and s not in excl)

        def pos(excl, over):
            """The lemma's own explicit arguments for its non-cap binders (excl dropped), by position."""
            return ' '.join(over.get(s, b) for s, b, k, w in nc if s not in excl)

        helpers = '''
/-- A `w <u K` test read back, for a counter and a bound under 2^64 (CS.rd63's form). -/
theorem rdUlt {i K : Nat} (hi : i < 18446744073709551616) (hK : K < 18446744073709551616) :
    Cmp.ult.ap (BitVec.ofNat 64 i) (BitVec.ofNat 64 K) = decide (i < K) := by
  have hi' : i % 18446744073709551616 = i := Nat.mod_eq_of_lt hi
  have hK' : K % 18446744073709551616 = K := Nat.mod_eq_of_lt hK
  show BitVec.ult _ _ = _
  simp [BitVec.ult, hi', hK']

/-- `toInt_s 64` of a counter under 2^63 is that natural (TLOps.toIntS64's form, for `ofNat`). -/
theorem toIntS64N {i : Nat} (hi : i < 9223372036854775808) :
    (MOp.toIntS .w64).apply [.bits .w64 (BitVec.ofNat 64 i)] = some (.int (i : Int)) := by
  have hm : i % 18446744073709551616 = i := Nat.mod_eq_of_lt (by omega)
  have hn : (BitVec.ofNat 64 i).toNat = i := by simp [BitVec.toNat_ofNat, hm]
  have ht : (BitVec.ofNat 64 i).toInt = (i : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (x := BitVec.ofNat 64 i) (by rw [hn]; show 2 * i < 18446744073709551616; omega), hn]
  show some (Const.int (BitVec.ofNat 64 i).toInt) = _
  rw [ht]

/-- A 0 stored just past P and i zeros extends the zeros by one (put_snoc at P ++ replicate i 0). -/
theorem put_rep_snoc (ua : Int) (P : List Nat) (g : Int → Int) (i : Nat) {q : Int} (hP : (P.length : Int) = q) :
    put ua (P ++ List.replicate (i + 1) 0) g = Function.update (put ua (P ++ List.replicate i 0) g) (ua + (q + i)) 0 := by
  have h := put_snoc ua (P ++ List.replicate i 0) g 0 (t := q + i)
    (by simp only [List.length_append, List.length_replicate]; push_cast; omega)
  rw [List.replicate_succ', ← List.append_assoc]
  exact h   -- bf-714: `Nat.cast_zero` is not in scope here; `((0 : Nat) : Int)` and `0` agree by defeq
'''
        # bf-714: the layout's slot is `name.addr`; the key `name_addr` matched nothing, so l1W stated a free s_name_addr and
        # the load at s_name_addr + c had no bound. Every override key is now checked against the layout.
        lnb = nb(['len', 'name.addr'])
        l_over = {'len': 'n', 'name.addr': '0'}
        for key in ('len', 'name.addr', 'q', H[3], O[3]):
            if key not in [s for s, _, _, _ in slots]:
                die('an override names %s, which is not a slot of T\'s layout' % key)

        def l1(sfx, exit_len):
            return f'''
/-- The strlen loop (blocks 1–3, W4) by strong induction on z − c, len = ofInt 64 c and name.addr = 0: name's bytes before z are
  nonzero (NoZ), so the loop counts c up to z, and at z (the zero) it leaves for block 4 with len = ofInt 64 z; in CPS. -/
theorem l1W{sfx} {lnb} (gC gB gL : Int → Int) (z : Int) (hzL : z < (Ln : Int)) (hz63 : z < 2 ^ 63)
    (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255)
    (H4 : {TW} v0 hC hB hL 4 {twv_args({'len': '(BitVec.ofInt 64 (%s))' % exit_len, 'name.addr': '0'})} gC gB gL) :
    ∀ (k : Nat) (n : BitVec 64) (c : Int), k = (z - c).toNat → 0 ≤ c → c ≤ z → n = BitVec.ofInt 64 c →
      {TW} v0 hC hB hL 1 {twv_args(l_over)} gC gB gL := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n c hk hc0 hcz hn
    subst hn
    have hcL : c < (Ln : Int) := by omega
    unfold TWV; refine goWj 1 rfl rfl rfl ?_; vnorm FatWj_subst
    -- `toIntS len`: c is in the i64 range (z < 2^63)
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 c))]) (c := .int c) rfl
      (by rw [constsOf_one, Option.bind_some]
          exact toIntS64 (by omega) (by have h63 : z < 9223372036854775808 := hz63; omega)) ?_
    -- the poison join after the load: name[c] is a byte (hbyte), in both forms of the cell's address
    have hbc : 0 ≤ fn (name + c) ∧ fn (name + c) ≤ 255 := hbyte c hc0 hcL
    have hbc' : 0 ≤ fn (name + (0 + c)) ∧ fn (name + (0 + c)) ≤ 255 := by simpa only [Int.zero_add] using hbc
    vrunVW FatWj_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- name[c] ≠ 0: c < z (byte z is 0); block 2, then block 3 (len++), then block 1 at c + 1
      have hb : BitVec.ofInt Width.w8.n (fn (name + c)) ≠ 0#Width.w8.n := by
        have h := not_dec_true hc
        simpa only [Int.zero_add] using h
      have hcz' : c < z := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      refine goWj 2 rfl rfl rfl ?_; vrunVW FatWj_subst
      refine goWj 3 rfl rfl rfl ?_; vrunVW FatWj_subst
      exact jWj (ih _ (by omega) _ (c + 1) rfl (by omega) (by omega) (by rw [BitVec.ofInt_add]; rfl)) rfl rfl
    · -- name[c] = 0: c = z by NoZ; block 4
      have hz : BitVec.ofInt Width.w8.n (fn (name + c)) = 0#Width.w8.n := by
        have h := dec_false hc
        simpa only [Int.zero_add] using h
      have hce : c = z := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact absurd hz (hnz c hc0 h)
        · exact h
      subst hce
      exact jWj H4 rfl rfl
'''

        def mset(nm, sfx, Lp, z, c, room, exit_k=None, step_room=None):
            b, i_, x, ctr, K, zs = Lp
            excl = [ctr, 'q']
            ek = K if exit_k is None else exit_k
            rm = K if step_room is None else step_room
            return f'''
/-- The memset (W6) at blocks {c}–{i_} by strong induction on {K} − i, the counter {ctr} = ofNat 64 i and q fixed: the heap holds
  P (|P| = q) then i zeros; block {b} stores 0 at q + i, block {i_} counts, and at i = {K} block {c} leaves for {x}; in CPS. -/
theorem {nm}{sfx} (P : List Nat) (g : Int → Int) (q : Int) (hP : (P.length : Int) = q) (hq0 : 0 ≤ q)
    (hroom : q + {rm} ≤ (Lc : Int)) {nb(excl)} (gB gL : Int → Int)
    (H{x} : {TW} v0 hC hB hL {x} {twv_args({ctr: '(BitVec.ofNat 64 %d)' % K, 'q': 'q'})} (put call (P ++ List.replicate {ek} 0) g) gB gL) :
    ∀ (k i : Nat) (w : BitVec 64) (G : Int → Int), k = {K} - i → i ≤ {K} → w = BitVec.ofNat 64 i →
      G = put call (P ++ List.replicate i 0) g → {TW} v0 hC hB hL {c} {twv_args({ctr: 'w', 'q': 'q'})} G gB gL := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i w G hk hi hw hG
    subst hw; subst hG
    unfold TWV; refine goWj {c} rfl rfl rfl ?_; vrunVW FatWj_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- i < {K}: block {b} stores 0 at q + i (region 2), block {i_} counts, then block {c} at i + 1
      have hlt : i < {K} := of_decide_eq_true ((rdUlt (K := {K}) (by omega) (by omega)).symm.trans hc)
      refine goWj {b} rfl rfl rfl ?_; vnorm FatWj_subst
      refine mopR (vs := [.const (.bits .w64 (BitVec.ofNat 64 i))]) (c := .int (i : Int)) rfl
        (by rw [constsOf_one, Option.bind_some]; exact toIntS64N (by omega)) ?_
      vrunVW FatWj_subst
      refine goWj {i_} rfl rfl rfl ?_; vrunVW FatWj_subst
      exact jWj (ih _ (by omega) (i + 1) _ _ rfl (by omega) (by rw [BitVec.ofNat_add]; rfl)
        (put_rep_snoc call P g i hP).symm) rfl rfl
    · -- i = {K}: block {x}
      have hge : ¬ i < {K} := of_decide_eq_false ((rdUlt (K := {K}) (by omega) (by omega)).symm.trans hc)
      have hiK : i = {K} := by omega
      subst hiK
      exact jWj H{x} rfl rfl
'''

        def zblk(nm, Lp, z, c, q0):
            b, i_, x, ctr, K, zs = Lp
            over = {s: ('(BitVec.ofNat 64 0)' if s == ctr else '0') for s in zs}
            return f'''
/-- Block {z} (`{bl[z][0]}`): {', '.join('%s := 0' % s for s in zs)}, then block {c}; in CPS. -/
theorem {nm} {nc_bind} (gC gB gL : Int → Int)
    (H{c} : {TW} v0 hC hB hL {c} {twv_args(over)} gC gB gL) :
    {TW} v0 hC hB hL {z} {twv_args()} gC gB gL := by
  unfold TWV; refine goWj {z} rfl rfl rfl ?_; vrunVW FatWj_subst
  exact jWj H{c} rfl rfl
'''

        Hb, Hi, Hx, Hc, HK, Hz = H
        Ob, Oi, Ox, Oc, OK, Oz = O
        # the composites: the zeroing block, then the loop from i = 0 (P = [] and q = 0 for the header)
        comp = f'''
/-- The header (W6, `memset(q, 0, {HK})`) from block 6: the heap gC becomes {HK} zeros from the region's base, w6 = {HK}, q = 0,
  then block {Hx}; in CPS. -/
theorem hdr6W {nc_bind} (gC gB gL : Int → Int) (hroom : {HK} ≤ (Lc : Int))
    (H{Hx} : {TW} v0 hC hB hL {Hx} {twv_args({'w6': '(BitVec.ofNat 64 %d)' % HK, 'q': '0'})} (put call ([] ++ List.replicate {HK} 0) gC) gB gL) :
    {TW} v0 hC hB hL 6 {twv_args()} gC gB gL :=
  w6W {S10} {pos([], {})} gC gB gL
    (m7W {S10} [] gC 0 rfl (le_refl 0) (by omega) {pos(['w6', 'q'], {})} gB gL H{Hx} _ 0 _ _ rfl (Nat.zero_le _) rfl
      (by rw [List.replicate_zero, List.append_nil, put_nil]))

/-- The OPT record's zeros (W6, `memset(q, 0, {OK})`) from block 47: the heap holds P (|P| = q), then {OK} zeros, w6137 = {OK},
  then block {Ox}; in CPS. -/
theorem opt47W (P : List Nat) (g : Int → Int) (q : Int) (hP : (P.length : Int) = q) (hq0 : 0 ≤ q) (hroom : q + {OK} ≤ (Lc : Int))
    {nb(['q'])} (gB gL : Int → Int)
    (H{Ox} : {TW} v0 hC hB hL {Ox} {twv_args({'w6137': '(BitVec.ofNat 64 %d)' % OK, 'q': 'q'})} (put call (P ++ List.replicate {OK} 0) g) gB gL) :
    {TW} v0 hC hB hL 47 {twv_args({'q': 'q'})} (put call P g) gB gL :=
  w47W {S10} {pos([], {'q': 'q'})} (put call P g) gB gL
    (m48W {S10} P g q hP hq0 hroom {pos(['w6137', 'q'], {})} gB gL H{Ox} _ 0 _ _ rfl (Nat.zero_le _) rfl
      (by rw [List.replicate_zero, List.append_nil]))
'''
        g5 = ('/-\n  STATUS-vir row 792 S3c-1 (PREDICTIONS-CARES-WHOLE-S3C-1; GENERATED by tools/mk_cares_whole_s1.py --s3c1, do not '
              'edit): the\n  whole\'s three LOOPS, read from T: strlen (b1-b3 -> b4, W4), the header memset (b6 zeroes %s, b7-b9 -> '
              'b%d, count %d)\n  and the OPT memset (b47 zeroes %s, b48-b50 -> b%d, count %d), the two memsets from one template; '
              'each a\n  strong induction in CPS, the memsets\' heap `put call (P ++ replicate i 0) g`.\n-/\n'
              'import Brownfield.GreenCaresV1\nimport Brownfield.GreenCaresWholeJ\n\nnamespace Brownfield.WJ\n'
              'open VIRC VIRL1 VIRL2\nopen Brownfield.SL (NoZ not_dec_true)\nopen Brownfield.SU (put put_nil put_snoc dec_false)\n'
              % (Hz, Hx, HK, Oz, Ox, OK)
              + helpers + '\n' + sec + l1('', 'z') + mset('m7W', '', H, 6, 7, HK) + mset('m48W', '', O, 47, 48, OK)
              + zblk('w6W', H, 6, 7, True) + zblk('w47W', O, 47, 48, False) + comp
              + '\nend\n\nend Brownfield.WJ\n\n'
              + ''.join('#print axioms Brownfield.WJ.%s\n' % a for a in (
                  'rdUlt', 'toIntS64N', 'put_rep_snoc', 'l1W', 'm7W', 'm48W', 'w6W', 'w47W', 'hdr6W', 'opt47W')))
        r5 = ('/-\n  STATUS-vir row 792 S3c-1 (PREDICTIONS-CARES-WHOLE-S3C-1; GENERATED by tools/mk_cares_whole_s1.py --s3c1, do not '
              'edit): the\n  RED file, three statement mutants: m7W_K13 (the exit claims 13 zeros), l1W_z1 (the exit claims len = '
              'z + 1) and\n  m7W_room11 (room for 11 bytes, not 12: the store at q + 11 has no rule). No green twin: the green '
              'file is the twin.\n-/\nimport Brownfield.GreenCaresWholeJS3c1\n\nnamespace Brownfield.WJR5\n'
              'open VIRC VIRL1 VIRL2\nopen Brownfield.WJ (TWV goWj jWj FatWj_subst rdUlt toIntS64N put_rep_snoc)\n'
              'open Brownfield.SL (NoZ not_dec_true)\nopen Brownfield.SU (put put_nil put_snoc dec_false)\n\n' + sec
              + mset('m7W', '_K13', H, 6, 7, HK, exit_k=13) + l1('_z1', 'z + 1') + mset('m7W', '_room11', H, 6, 7, HK, step_room=11)
              + '\nend\n\nend Brownfield.WJR5\n')
        for fn_, txt in (('GreenCaresWholeJS3c1.lean', g5), ('GreenCaresWholeJS3c1Red.lean', r5)):
            with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote GreenCaresWholeJS3c1.lean, GreenCaresWholeJS3c1Red.lean: strlen b1-b3 -> b4 (len); header b6 zeroes %s, '
              'b7-b9 -> b%d on %s x %d; OPT b47 zeroes %s, b48-b50 -> b%d on %s x %d' % (Hz, Hx, Hc, HK, Oz, Ox, Oc, OK))
        return 0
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
