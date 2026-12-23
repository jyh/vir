#!/usr/bin/env python3
"""mk_dn_s1b.py — STATUS-vir row 843 S1b (PREDICTIONS-DN-S1B): the STATEMENT LAYER of musl v1.1.2's `__dn_expand` over its
HARDENED term (cut_planner.EXTRA `dn_v2_j`, Brownfield/TL_dn_expand_fixed_mcvj.lean), in the value-skeleton form of
tools/mk_unesc_w_s1.py and strlcpy's hardened two-region form (GreenStrlcpyCvJ1: the loaded region first, the stored second,
`vrunVJ`), GENERATED so nothing in it is typed:
- the term: refused unless T regenerates the TL file byte for byte (cut_planner.build);
- the chain: T's labels less the last (the default under --no-default) are the tested blocks; `splitN` takes twice their number;
- the default: tools/splice_default.py's text at the last tested tag, refused unless T's default block returns retval;
- the state `sDn`: one binder per slot of info['layout'], its Lean kind read from T's INITIAL tuple (the wrapper's letOp width
  for the i32 parameter, an Int for B1's `poff` slots, a cap for a region) and refused unless it agrees with the slot's class;
- the regions: base then dest (REGION_ORDER), refused unless they are T's caps exactly, base is never stored and dest is;
- the smoke lemmas, each block's jumps and memory ops read from T and refused unless they are the shape the lemma assumes:
  d31 (the return into PostDn), d4 (B1's shared cap: a load of base's cell p with its poison join), d3 (B3's phi widened by hand,
  sext then toIntS, the shape refused otherwise; B4's re-read of dest.addr; movechk's probe of dest; B2's equality p = end);
- the closed examples at D1, D2, D3 (Brownfield.DNW, rows 841-842) and D4, a census case chosen by a RULE (the first case in
  census order, TARGETED then POPULATION, with space ≥ 1 whose v1.1.2 mirror output returns a length and writes a cell ≥ 128),
  its store built as tools/mk_dn_wit.py builds one (base at 0, dest at the message's length, dest space cells of 0xAA) and T's own
  interpreter run on it (refused unless DONE with the mirror's return value);
- the RED file: d3 without dest's bound, d4 without the byte fact, d4 without p's bound, and D1's post link with dest claimed
  unwritten. Its expected error lines are printed (RED-LINES), never typed.
ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
usage: python3 -I tools/mk_dn_s1b.py OUTDIR   (writes OUTDIR/Brownfield/GreenDnJ.lean and OUTDIR/attempts/GreenDnJRed.lean; either
       existing is refused)"""
import importlib.util
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
KEY = 'dn_v2_j'
REGION_ORDER = ['base', 'dest']                  # base loaded only (region 1), dest stored and loaded (region 2)
KIND = {'param': 'bits', 'slot': 'bits', 'off': 'int', 'cap': 'cap', 'phi': 'bits', 'poff': 'int'}
FILL = 0xAA
DS = ['D1', 'D2', 'D3']                           # Brownfield.DNW's witnesses (DnExpandWit, DnExpandWitH)
PRE = {'D1': 'DNR.preD1', 'D3': 'DNH.preD3'}      # their stores' preconditions where already proved; D2, D4 by DNR.pre2


def load(name, path=None, argv=None):
    spec = importlib.util.spec_from_file_location(name, path or os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def die(msg):
    sys.exit('REFUSED: ' + msg)


def main(argv):
    if len(argv) != 2:
        die('usage: mk_dn_s1b.py OUTDIR')
    outdir = argv[1]
    outs = [os.path.join(outdir, 'Brownfield', 'GreenDnJ.lean'), os.path.join(outdir, 'attempts', 'GreenDnJRed.lean')]
    for o in outs:
        if os.path.exists(o):
            die('%s exists' % o)
    CP = load('cut_planner')
    CS1 = load('mk_cares_whole_s1')
    name, ll, flags, tl = [p for p in CP.EXTRA if p[0] == KEY][0]
    prog, info, same, nbytes, sha, lname = CP.build(name, ll, flags, tl)
    if not same:
        die('T does not regenerate %s' % tl)
    body = lname + '_body'
    labels = info['labels']
    tested = len(labels) - 1
    layout = info['layout']
    widths, comps = CS1.initial_tuple(prog)
    if comps[0] != ('int', 0) or len(comps) != len(layout) + 1:
        die('the entry state has %d components after the tag, the layout %d slots' % (len(comps) - 1, len(layout)))
    slots = []                                    # (class, slot name, binder, kind, width)
    for (cls, sname), c in zip(layout, comps[1:]):
        if c[0] == 'var':
            if c[1] in widths:
                k, w = 'bits', widths[c[1]]
            elif cls == 'poff' and c[1].startswith('ARG_'):
                k, w = 'int', None
            elif cls == 'cap' and c[1].startswith('CAP_'):
                k, w = 'cap', None
            else:
                die('slot (%s, %s): a variable initial value %r' % (cls, sname, c))
        elif c[0] == 'bits':
            k, w = 'bits', c[1]
        elif c[0] in ('int', 'bool'):
            k, w = c[0], None
        else:
            die('slot (%s, %s): initial value %r' % (cls, sname, c))
        if KIND.get(cls) != k:
            die('slot (%s, %s): the class says %s, the initial value is %s' % (cls, sname, KIND.get(cls), k))
        b = sname if cls == 'cap' else 's_' + sname.replace('.', '_')
        slots.append((cls, sname, b, k, w))
    if len(set(s[2] for s in slots)) != len(slots):
        die('two slots share a binder')
    caps = [s[1] for s in slots if s[3] == 'cap']
    if caps != REGION_ORDER:
        die('T\'s caps %s are not REGION_ORDER %s' % (caps, REGION_ORDER))
    bind = {(s[0], s[1]): s[2] for s in slots}
    need = [('slot', 'retval'), ('off', 'p'), ('off', 'end.addr'), ('off', 'dest.addr'), ('off', 'dend'), ('slot', 'len'),
            ('phi', 'cond'), ('poff', 'end'), ('poff', 'src')]
    for n in need:
        if n not in bind:
            die('the layout has no slot %s' % (n,))
    B = {n[1] if n[0] != 'poff' else 'poff_' + n[1]: bind[n] for n in need}
    sp = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'splice_default.py'), os.path.join(ROOT, tl), body,
                         str(tested - 1)], capture_output=True, text=True)
    if sp.returncode:
        die('splice_default rc %d: %s' % (sp.returncode, sp.stderr))
    dret = sp.stdout.strip()

    # ---- the blocks the lemmas step, read from T
    names = ['tag'] + [s[1] if s[0] != 'poff' else 'poff_' + s[1] for s in slots]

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
    stored = set()
    for k, (lab, b) in bl.items():
        stored.update(c for op, c, probe in memops(b, {}, []) if op == 'store')
    if stored != {'dest'}:
        die('the stored regions are %s, not dest alone (the order puts the one stored region second)' % sorted(stored))
    want = {4: ([5, 6], [('load', 'base')], 1), 3: ([4, 5], [('load', 'dest')], 0)}
    for k, (js, ms, npr) in want.items():
        lab, b = bl[k]
        gj = sorted(set(CS1.jumps(b, [])))
        allm = memops(b, {}, [])
        gm = [(op, c) for op, c, probe in allm if not probe]
        if gj != js or gm != ms or sum(p for _, _, p in allm) != npr:
            die('b%d: jumps %s, memory %s, %d probes; the lemma assumes %s, %s, %d' % (
                k, gj, gm, sum(p for _, _, p in allm), js, ms, npr))
    b3 = bl[3][1]
    if not (b3[0] == 'letOp' and b3[1] == ('m', ('sext', 32, 64)) and slot_name(b3[2][0]) == 'cond'
            and b3[4][0] == 'letOp' and b3[4][1] == ('m', ('toIntS', 64)) and b3[4][4][0] == 'ite'):
        die('b3 does not open with sext 32 64 of the phi, then toIntS 64, then a test (the hand steps assume it)')
    if bl[tested][1][0] != 'ret' or slot_name(bl[tested][1][1]) != 'retval':
        die('the default returns %s, not retval' % slot_name(bl[tested][1][1]))
    if [x for x in info.get('liveload', [])] != [('1', 'dest.addr', 'cond.end')]:
        die('B4\'s live loads are %s, not dest.addr re-read in cond.end alone' % info.get('liveload'))

    # ---- D4: the census case chosen by the rule, its store, and T's run on it
    if 'memset(dest, 0xAA,' not in open(os.path.join(ROOT, 'object-MUSL', 'dn_native.c'), encoding='utf-8').read():
        die('dn_native.c does not fill dest with 0xAA')
    SPEC = load('dn_spec')
    dnc = load('dn_census', os.path.join(ROOT, 'object-MUSL', 'dn_census.py'), ['dn_census.py', '-'])
    pick = None
    for cname, msg, src, space in dnc.TARGETED + dnc.population():
        r, w = SPEC.spec(msg, len(msg), src, space)
        if space >= 1 and r != -1 and any(x >= 128 for x in w):
            pick = (cname.split(' ')[0], msg, src, space, r, w)
            break
    if pick is None:
        die('no census case meets D4\'s rule')
    d4tag, d4msg, d4src, d4space, d4r, d4w = pick
    d4end = len(d4msg)
    if not 0 <= d4src <= d4end:
        die('D4 breaks B1')
    d4dest = [FILL] * d4space
    pB, pD = 0, len(d4msg)
    T = load('llvm2s1')
    H = {pB + i: x for i, x in enumerate(d4msg)}
    H.update({pD + j: x for j, x in enumerate(d4dest)})
    res = T.interp(prog, {'base': ('cap', pB), 'dest': ('cap', pD), 'end': d4end, 'src': d4src, 'space': d4space},
                   {'H': dict(H), 'R': {pB: len(d4msg), pD: d4space}}, fuel=400000)
    if res[0] != 'done' or res[1][0] != 'bits' or T._sx(res[1][2], 32) != d4r:
        die('T on D4: %r, not DONE returning %d' % (res[:1] + res[2:3], d4r))
    t_steps = res[2]

    # ---- text
    def ty(k, w):
        return {'bits': 'BitVec %d' % (w or 0), 'int': 'Int', 'cap': 'Int', 'bool': 'Bool'}[k]

    def atom(b, k, w):
        return {'bits': '(.const (.bits .w%d %s))' % (w or 0, b), 'int': '(.const (.int %s))' % b,
                'cap': '(.const (.cap %s))' % b, 'bool': '(.const (.bool %s))' % b}[k]

    nc = [s for s in slots if s[3] != 'cap']

    def binders(drop=()):
        return ' '.join('(%s : %s)' % (s[2], ty(s[3], s[4])) for s in nc if s[2] not in drop)

    def args(over=None):
        over = over or {}
        return ' '.join(over.get(s[2], s[2]) for s in nc)

    sd_bind = '(n : Nat) ' + ' '.join('(%s : %s)' % (s[2], ty(s[3], s[4])) for s in slots)
    sd_text = '.pair (.const (.int n)) ' + ''.join('(.pair %s ' % atom(s[2], s[3], s[4]) for s in slots) + \
        '(.const (.int 0))' + ')' * len(slots)
    sd_args = ' '.join(s[2] for s in slots)
    TD = 'TDn base dest Lb Ld fb gd o'
    flagtxt = ' '.join(CP.flag_argv(flags))

    def tdn(n, over=None, g='g'):
        return '%s %d %s %s' % (TD, n, args(over), g)

    head = f'''/-
  STATUS-vir row 843 S1b (PREDICTIONS-DN-S1B; GENERATED by tools/mk_dn_s1b.py, do not edit): the STATEMENT LAYER of musl
  v1.1.2's __dn_expand over its HARDENED term (TL_{lname}.lean; cut_planner `{KEY}`), in the value-skeleton form of
  GreenUnescWJ and strlcpy's two-region form: the chain of {tested} tested blocks and the default (`splitN {2 * tested}`), the
  default spliced by tools/splice_default.py, the state `sDn` with one binder per slot of T's layout ({len(slots)} after the tag;
  kinds read from T's initial tuple), and TWO regions, base (loaded only) then dest (stored and loaded), `∗`.
  The CLAIM `DnClaim` (stated here, proved by S2-S4): under B1, dest a region of exactly `space` cells (an i32 ≥ 0), base's cells
  bytes and end ≤ 65,535, the closed term returns S1a's `dnSpec` value and leaves dest holding its cells over the old contents.
  Closed examples at D1, D2, D3 and D4 (census {d4tag}, chosen by a rule: the first census case with space ≥ 1 whose output
  returns a length and writes a cell ≥ 128): each store meets the precondition, the term's IR run from it ends with exactly S1a's
  `dnOut` (return value and every dest cell), and the post's contents at that store read as `dnOut`.
  Smoke lemmas (CPS, `vrunVJ`): d31 the return into PostDn; d4 B1's shared cap (base's cell p and its poison join); d3 B3's phi
  (widened by hand: sext, toIntS), B4's re-read of dest.addr, movechk's probe of dest's cell, and B2's equality p = end.
  T: {flagtxt}. ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.DivergeDnExpand
import Brownfield.DnSpec
import Brownfield.S2B.StepJ

namespace Brownfield.DNV
open VIRC VIRL1 VIRL2
'''
    skel = f'''
def DlDn : Tm₂ := raiseT {body}
def FatDn : Atom₂ := .fix tunit tunit DlDn

/-- T's dispatcher for musl v1.1.2 is a `chain` of {tested} tested blocks and a default (kernel-checked, every tag). -/
theorem dn_chain : {body} =
    chain 0 (splitN {2 * tested} {body}).1 (splitN {2 * tested} {body}).2 := rfl
example : (splitN {2 * tested} {body}).1.length = {tested} := rfl

/-- The default (block {tested}, `{labels[-1]}`): `ret retval` (spliced, never typed). -/
def dRetDn : Code := {dret}
theorem dn_default : (splitN {2 * tested} {body}).2 = dRetDn := rfl

theorem FatDn_subst (k : Nat) (v : Atom₂) : Atom.subst FatDn k v = FatDn :=
  Atom.subst_wfB FatDn v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, then one component per slot of T's layout ({', '.join('%s %s' % (s[0], s[1]) for s in slots)}). -/
def sDn {sd_bind} : Atom₂ :=
  {sd_text}

/-! ## The statement: B1, dest's size, the message, the post, the claim -/

/-- B1, the caller's contract T assumes (ONE-REGION): end and src are offsets into base's region, 0 ≤ src ≤ end ≤ its length. -/
abbrev B1 (Lb : Nat) (en src : Int) : Prop := 0 ≤ src ∧ src ≤ en ∧ en ≤ (Lb : Int)

/-- dest is a region of exactly `space` cells, and space is an i32 ≥ 0 (the C parameter `int space`). -/
abbrev SpaceOK (Ld : Nat) (space : Int) : Prop := 0 ≤ space ∧ space < 2147483648 ∧ (Ld : Int) = space

/-- end is within a DNS message's limit. The counter i is a CHECKED i32 stepping by 2 while i < end, so an end near 2^31 makes the
  term fault on a long enough walk (a pointer to itself); the claim takes DNS's own bound. -/
abbrev MsgLen (en : Int) : Prop := en ≤ 65535

/-- Every cell of base's region is a byte (the hardened term's poison join reads each load so). -/
def Bytes (base : Int) (Lb : Nat) (fb : Int → Int) : Prop :=
  ∀ k, 0 ≤ k → k < (Lb : Int) → 0 ≤ fb (base + k) ∧ fb (base + k) ≤ 255

/-- A finite check of `Bytes`, by `decide` at a closed store. -/
theorem bytes_of_nat (base : Int) (Lb : Nat) (fb : Int → Int)
    (h : ∀ i : Nat, i < Lb → 0 ≤ fb (base + i) ∧ fb (base + i) ≤ 255) : Bytes base Lb fb := by
  intro k h0 h1
  have hk := h k.toNat (by omega)
  rwa [show base + ((k.toNat : Nat) : Int) = base + k by omega] at hk

/-- The message S1a's spec reads: base's first `en` cells (offset 0 is `base`). -/
def msgOf (base : Int) (fb : Int → Int) (en : Int) : List Int := (List.range en.toNat).map (fun k => fb (base + k))

/-- dest's contents with `w` written from its base, `gd` (its old contents) elsewhere. -/
def dnPut (dest : Int) (w : List Int) (gd : Int → Int) : Int → Int :=
  fun a => if dest ≤ a ∧ a < dest + w.length then w.getD (a - dest).toNat 0 else gd a

/-- The post: the result is o's return value as an i32; base unchanged; dest holding o's written cells over gd. -/
def PostDn (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int) : Atom₂ → Assn :=
  fun v σ => v = .const (.bits .w32 (BitVec.ofInt 32 o.1)) ∧ (RegionAt base Lb fb ∗ RegionAt dest Ld (dnPut dest o.2 gd)) σ

/-- ROW 843's CLAIM, stated before S2-S4 prove it: from base holding a message of bytes (B1, end ≤ 65,535) and dest a region of
  `space` cells, musl v1.1.2's closed term returns S1a's spec value and leaves dest holding the spec's cells over its old contents,
  base unchanged. NOT PROVED HERE: S1b pins the statement and witnesses it at four closed stores (below). -/
def DnClaim : Prop :=
  ∀ (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int),
    B1 Lb en src → SpaceOK Ld space → MsgLen en → Bytes base Lb fb →
    Triple (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v2 en src space) base dest)
      (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space))

/-- The value triple from block n's entry, with dest's current contents g. -/
def TDn (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int) (n : Nat)
    {binders()}
    (g : Int → Int) : Prop :=
  Triple (RegionAt base Lb fb ∗ RegionAt dest Ld g) (.app FatDn (sDn n {sd_args}))
    (PostDn base dest Lb Ld fb gd o)

theorem goDn {{P : Assn}} {{Q : Atom₂ → Assn}} {{a v : Atom₂}} {{c : Code}} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatDn)) = some (.const (.int t)))
    (hb : (splitN {2 * tested} {body}).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatDn) Q) : Triple P (.app FatDn a) Q :=
  enter t dn_chain ha hv hb h

theorem goRDn {{P : Assn}} {{Q : Atom₂ → Assn}} {{a v : Atom₂}} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatDn)) = some (.const (.int {tested})))
    (h : Triple P (((raiseT dRetDn).subst 0 v).subst 0 FatDn) Q) : Triple P (.app FatDn a) Q := by
  rw [← dn_default] at h
  exact enter_default {tested} dn_chain ha hv rfl h

theorem jDn {{P : Assn}} {{Q : Atom₂ → Assn}} {{a a' v : Atom₂}} (h : Triple P (.app FatDn a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatDn a) Q :=
  jump_congr h ha ha'
'''
    rv, p, ea, da = B['retval'], B['p'], B['end.addr'], B['dest.addr']
    cond, ln, dend = B['cond'], B['len'], B['dend']

    def smoke(nm, drop=(), suffix=''):
        if nm == 'd31':
            return f'''/-- Block {tested} (`{labels[-1]}`): `ret retval` into PostDn, retval holding o's return value and dest o's cells over gd. -/
theorem d31 {binders((rv,))} :
    {tdn(tested, {rv: '(BitVec.ofInt 32 o.1)'}, '(dnPut dest o.2 gd)')} := by
  unfold TDn; refine goRDn rfl rfl ?_; unfold dRetDn
  vrunVJ FatDn_subst; exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)
'''
        if nm == 'd4':
            hyps = [('hp0', '(hp0 : 0 ≤ %s)' % p), ('hpL', '(hpL : %s < (Lb : Int))' % p),
                    ('hb', '(hb : 0 ≤ fb (base + %s) ∧ fb (base + %s) ≤ 255)' % (p, p))]
            hy = ' '.join(h for k, h in hyps if k not in drop)
            return f'''/-- Block 4 (`{bl[4][0]}`, `!*p`): B1's shared cap: a load of base's cell p (region 1) and its poison join (the byte
  fact), then block 6 (a nonzero byte) or block 5 (zero); in CPS.{' MUTANT: without ' + ', '.join(drop) + '.' if drop else ''} -/
theorem d4{suffix} {binders()} (g : Int → Int)
    {hy}
    (H6 : {tdn(6)}) (H5 : {tdn(5)}) :
    {tdn(4)} := by
  unfold TDn; refine goDn 4 rfl rfl rfl ?_; vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
  · exact jDn H6 rfl rfl
  · exact jDn H5 rfl rfl
'''
        if nm == 'd3':
            hyps = [('hk0', '(hk0 : 0 ≤ k)'), ('hk', '(hk : k ≤ 254)'),
                    ('hpos', '(hpos : 0 < %s + k)' % da), ('hLd', '(hLd : %s + k ≤ (Ld : Int))' % da)]
            hy = ' '.join(h for kk, h in hyps if kk not in drop)
            over = {cond: '(BitVec.ofInt 32 k)'}
            over_j = dict(over)
            over_j.update({ln: 'r', dend: 'd'})
            return f'''/-- Block 3 (`{bl[3][0]}`): B3's phi (the clamped space k, widened by hand: sext 32→64, toIntS 64), B4's re-read of
  dest.addr, movechk's probe of dest's cell dest.addr + k − 1 (region 2; the offset is not 0), and B2's equality p = end; then
  block 5 (p = end) or block 4, len := −1 and dend := dest.addr + k; in CPS.{' MUTANT: without ' + ', '.join(drop) + '.' if drop else ''} -/
theorem d3{suffix} {binders((cond,))} (g : Int → Int) (k : Int)
    {hy}
    (H5 : ∀ (r : BitVec 32) (d : Int), {tdn(5, over_j)})
    (H4 : ∀ (r : BitVec 32) (d : Int), {tdn(4, over_j)}) :
    {tdn(3, over)} := by
  unfold TDn; refine goDn 3 rfl rfl rfl ?_; vnorm FatDn_subst
  refine mopR (vs := [.const (.bits .w32 (BitVec.ofInt 32 k))]) (c := .bits .w64 (BitVec.ofInt 64 k)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact sext32_64 (by omega) (by omega)) ?_
  vnorm FatDn_subst
  refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 k))]) (c := .int k) rfl
    (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
  vrunVJ FatDn_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
  · exact jDn (H5 _ _) rfl rfl
  · exact jDn (H4 _ _) rfl rfl
'''
        raise ValueError(nm)

    sec = '(base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (o : Int × List Int)'
    smokes = '\nsection\nvariable ' + sec + '\n\n' + smoke('d31') + '\n' + smoke('d4') + '\n' + smoke('d3') + '\nend\n'

    # the closed stores
    wit = f'''
/-! ## The closed stores D1-D4: the precondition holds, the term's run ends with S1a's `dnOut`, the post reads as `dnOut` -/

/-- D4: census case {d4tag} (the rule: the first census case with space ≥ 1 whose v1.1.2 output returns a length and writes a cell
  ≥ 128): base at {pB} ({len(d4msg)} bytes), dest at {pD} ({d4space} cells of 0x{FILL:02X}); end {d4end}, src {d4src}, space {d4space}. Its
  spec writes {d4w} and returns {d4r}. T, from this store: DONE at step {t_steps} returning {d4r}. -/
def msgD4 : List Int := {d4msg}
def destD4 : List Int := {d4dest}
def bBD4 : Int := {pB}
def bDD4 : Int := {pD}
def endD4 : Int := {d4end}
def srcD4 : Int := {d4src}
def spaceD4 : Int := {d4space}

/-- A finished run's observable outcome: the returned i32 read signed, and n cells of the store from p; `none` if not finished. -/
def outOf (s : St × Store) (p : Int) (n : Nat) : Option (Int × List Int) :=
  match s.1 with
  | .done (.const (.bits .w32 x)) => some (x.toInt, (List.range n).map (fun k => (s.2.H.lookup (p + k)).getD 0))
  | _ => none
'''
    dnames = {d: ('DNW.msg%s' % d, 'DNW.dest%s' % d, 'DNW.bB%s' % d, 'DNW.bD%s' % d, 'DNW.end%s' % d, 'DNW.src%s' % d,
                  'DNW.space%s' % d) for d in DS}
    dnames['D4'] = ('msgD4', 'destD4', 'bBD4', 'bDD4', 'endD4', 'srcD4', 'spaceD4')
    for d in DS + ['D4']:
        m, de, bb, bd, en, sr, spc = dnames[d]
        st = 'DNR.wst2 %s %s %s %s' % (m, de, bb, bd)
        pre_src = PRE.get(d, None)
        if pre_src is None:
            pre_src = 'store%s' % d
            wit += f'''
/-- {d}: the witness store's two regions and well-formedness, from L2's op triples (DNR.pre2, as DNR.preD1). -/
theorem store{d} : DNR.P2 {m} {de} {bb} {bd} ({st}) ∧ Store.WF ({st}) :=
  DNR.pre2 _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
'''
        spec = '(DNS.dnSpec (msgOf %s (SRW.byteAt %s %s) %s) %s %s %s)' % (bb, bb, m, en, en, sr, spc)
        wit += f'''
/-- {d}: the store meets DnClaim's precondition (the two regions, B1, dest's size, end's bound, base's bytes). -/
theorem pre{d} : (RegionAt {bb} {m}.length (SRW.byteAt {bb} {m}) ∗ RegionAt {bd} {de}.length (SRW.byteAt {bd} {de}))
      ({st}) ∧ Store.WF ({st}) ∧ B1 {m}.length {en} {sr} ∧ SpaceOK {de}.length {spc} ∧ MsgLen {en} ∧
      Bytes {bb} {m}.length (SRW.byteAt {bb} {m}) :=
  ⟨sep_comm {pre_src}.1, {pre_src}.2, by decide, by decide, by decide, bytes_of_nat _ _ _ (by decide)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- {d}: the term's IR run from that store ends with S1a's `dnOut` (checked against the native binary there): the return value and
  every one of dest's cells. -/
theorem run{d} : outOf (runIR 4000 (.run (lowerT (DNR.eD (DNJ.e_v2 {en} {sr} {spc}) {bb} {bd})) [] [], {st}))
    {bd} {spc}.toNat = some (DNS.dnOut {m} {en} {sr} {spc}) := by
  decide +kernel

/-- {d}: the post's contents at that store (the spec's value; dest's cells from dnPut over the old contents) read as `dnOut`. -/
theorem post{d} : DNS.dnOut {m} {en} {sr} {spc} =
    ({spec}.1, (List.range {spc}.toNat).map (fun k => dnPut {bd} {spec}.2 (SRW.byteAt {bd} {de}) ({bd} + k))) := by
  decide +kernel
'''
    axioms = ['dn_chain', 'bytes_of_nat', 'd31', 'd4', 'd3'] + ['%s%s' % (t, d) for d in DS + ['D4'] for t in ('pre', 'run', 'post')]
    main_txt = head + skel + smokes + wit + '\nend Brownfield.DNV\n\n' + ''.join(
        '#print axioms Brownfield.DNV.%s\n' % n for n in axioms)

    # the red file
    m, de, bb, bd, en, sr, spc = dnames['D1']
    spec1 = '(DNS.dnSpec (msgOf %s (SRW.byteAt %s %s) %s) %s %s %s)' % (bb, bb, m, en, en, sr, spc)
    red_head = f'''/-
  STATUS-vir row 843 S1b (PREDICTIONS-DN-S1B; GENERATED by tools/mk_dn_s1b.py, do not edit): the RED file. Each declaration is a
  GreenDnJ text with ONE change: d3 without dest's bound hLd (movechk's probe of dest's cell is then out of reach), d4 without the
  byte fact hb (the poison join's test is then undecided), d4 without p's bound hpL (base's load is then out of reach), and D1's
  post link with dest claimed unwritten (dnPut of [] for the spec's cells). ASSUMED (B1): end and src are offsets into base.
-/
import Brownfield.GreenDnJ

namespace Brownfield.DNV
open VIRC VIRL1 VIRL2

section
variable {sec}

'''
    red_txt = red_head + smoke('d3', ('hLd',), '_noLd') + '\n' + smoke('d4', ('hb',), '_noByte') + '\n' + \
        smoke('d4', ('hpL',), '_noBound') + '\nend\n' + f'''
/-- D1's post link with dest claimed UNWRITTEN: false, since D1 writes four cells. -/
theorem postD1_red : DNS.dnOut {m} {en} {sr} {spc} =
    ({spec1}.1, (List.range {spc}.toNat).map (fun k => dnPut {bd} [] (SRW.byteAt {bd} {de}) ({bd} + k))) := by
  decide +kernel

end Brownfield.DNV
'''
    lines = red_txt.split('\n')
    redlines = []
    for nm in ('d3_noLd', 'd4_noByte', 'd4_noBound', 'postD1_red'):
        i0 = [i for i, l in enumerate(lines) if l.startswith('theorem %s ' % nm)][0]
        key = 'refine ite_cases' if nm != 'postD1_red' else 'decide +kernel'
        i1 = [i for i in range(i0, len(lines)) if lines[i].strip().startswith(key)][0]
        redlines.append('%s:%d' % (nm, i1 + 1))
    for path, txt in zip(outs, (main_txt, red_txt)):
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, 'x', encoding='utf-8') as f:
            f.write(txt)
        print('wrote %s (%d B, %d lines)' % (os.path.relpath(path, outdir), len(txt.encode('utf-8')), txt.count('\n')))
    print('chain %d tested, splitN %d; %d slots after the tag; regions %s; D4 = %s (T: DONE at step %d returning %d)' % (
        tested, 2 * tested, len(slots), REGION_ORDER, d4tag, t_steps, d4r))
    print('#print axioms lines: %d' % len(axioms))
    print('RED-LINES: ' + ' '.join(redlines))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
