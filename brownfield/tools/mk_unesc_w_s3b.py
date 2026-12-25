#!/usr/bin/env python3
"""mk_unesc_w_s3b.py — STATUS-vir row 827 stage S3b: the stage-3 FRAME of sudo set_cmnd's FIXED W twin and its 29 block lemmas,
GENERATED from T's term (PLAN-UNESC-W-X86-S3 §2-§3; the c-ares whole's S3 generators the template).

usage: python3 -I tools/mk_unesc_w_s3b.py OUT.lean [--arm] [--profile]   (any cwd; OUT is refused if it exists)
       python3 -I tools/mk_unesc_w_s3b.py --print                        (the derived jump table only)
  --arm      every stepper call S3a's `vrunRSNJGD` (no bound from a dispatch's read), namespace Brownfield.SRCUWA: THE ARM;
  --profile  `set_option Elab.async false` after the imports and `#count_heartbeats in` BEFORE each declaration's docstring
             (and before a BUDGET line), card count-heartbeats-async: a reading is elaboration and kernel.

What is DERIVED from T (cut_planner.build + blocks_of, refused unless T regenerates TL_unesc_w_fixed_mcvj.lean byte for byte,
CP1): every block's jump targets and each target's new state, slot by slot, from the JUMP tuples T wrote. A slot's new value is
rendered by RENDER (a slot `x.k` is the slot's own name; a closed constant, a `+1`/`-1` on a slot) or, for a name bound by a
`letOp` in the block, by BOUND, keyed by (name, op, args) as block_map renders them, so a renamed or re-aimed op is REFUSED
(rc 5), never guessed. The caps (x.7-x.10) and the trailing constant must be unchanged, or the jump is refused. Two leaves of one
block jumping to one target with different states are refused (one hypothesis per target).
What is HAND-WRITTEN here (the proof's design, PLAN §3): FRAME, each block's region (its premises), DOC, the tag slot of b11
(a loaded cell: its successors are taken at EVERY tag), b3's strlen premise (its read's bound, `toNat_lt_of_disp`), b27's
split (srcR_iteB before the stepper) and b28 (the default, entered by goRRU).
The helm's condition rides with every result (@130,049,419): under --in-tag the caller's pointer array holds TAGS (0 NULL, j the
caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = 'unesc_w_fixed_j'
SLOTS = ['s_size', 's_d7', 's_av', 's_to', 's_from', 's_retval', 'NewArgv', 'call', 's1', 's2', 's_retval_nul', 's_from_tag']
CAPS = {7, 8, 9, 10}
STATE = ['s_size', 's_d7', 's_av', 's_to', 's_from', 's_retval', 's_retval_nul', 's_from_tag']
BINDERS = '(s_size s_d7 : BitVec 64) (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int)'

RENDER = {'(64, 0)': '0', '(0,)': '0', '(False,)': 'false', '(True,)': 'true', 'add[(0,), (1,)]': '1',
          'add[x.3, (1,)]': '(s_av + 1)', 'add[x.4, (1,)]': '(s_to + 1)', 'add[x.5, (1,)]': '(s_from + 1)',
          'add[x.4, (-1,)]': '(s_to + -1)'}
BOUND = {('inc', "m:(('bin', 'add', 64),)", 'x.2, (64, 1)'): '(s_d7 + 1)',
         ('add2', "m:(('bin', 'add', 64),)", 'x.1, add'): '(s_size + (s_d7 + 1))',
         ('add', "m:(('bin', 'add', 64),)", 'x.2, (64, 1)'): None}   # add2's operand, checked through add2
FREE_TAG = {('16', 'load', 'cv9, x.3')}                            # b11: the loaded tag; its successors are taken at every tag
# b1 and b11 test the loaded tag by `not[eq[v, (0,)]]`, an Int prim on a free cell: RSN's rules neither decide it (free) nor
# split it (`inR_not_const` takes `not[const]` only), so the stepper stops there; it is SPLIT after the run (srcR_iteB). b27's
# `to − 1 = 0` is split BEFORE the run (it is the block's first term and both arms then step).
SPLIT_AFTER = {1, 11}
# A DISCLOSED budget at a MEASURED need (card heartbeats-per-decl, the 177th head's arm A): bf-914 profiled block 22 (dry
# attempts copy, async off, elaboration and kernel) at 354,270 heartbeats, over the default 200,000. One declaration only.
BUDGET = {22: 400000}

# region of each block: its premises, and the premises its predecessors discharge (PLAN §3: av, to, from bounded where used)
FRAME = {0: 'SRU', 1: 'SU1', 2: 'SU1', 3: 'SU1', 4: 'SU1', 5: 'SU1', 6: 'SU1', 7: 'SRU', 8: 'SRU', 9: 'SRU', 10: 'SRU',
         11: 'SU3', 12: 'SU2', 13: 'SU2', 14: 'SU2', 15: 'SU2', 16: 'SU2', 17: 'SU2', 18: 'SU2', 19: 'SU2', 20: 'SU2',
         21: 'SRU', 22: 'SU2', 23: 'SU2', 24: 'SRU', 25: 'SU3', 26: 'SU3', 27: 'SU4', 28: 'SRU'}
INTRO = {'SRU': [], 'SU1': ['ha0', 'haL'], 'SU2': ['ha0', 'haL', 'ht0', 'htL', 'hf0', 'hfL'], 'SU3': ['ha0', 'haL', 'ht0', 'htL'],
         'SU4': ['ht0', 'htL']}
FARGS = {'SRU': 'R NewArgv call s1 s2', 'SU1': 'R NewArgv call s1 s2 La Lc', 'SU2': 'R NewArgv call s1 s2 La Lc',
         'SU3': 'R NewArgv call s1 s2 La Lc', 'SU4': 'R NewArgv call s1 s2 La Lc'}

DOC = {
    0: 'the guard on 0 + 1 closed, the probe NewArgv[0] (so 0 < La), av := 1, d7 := 0, to := 0, from := 0',
    1: 'NewArgv[av] loaded (so av < La), its tag tested by `not[eq[v, 0]]` (SPLIT after the run): block 2 or the loop\'s '
       'exit, block 7',
    2: 'd7 := 0, then the strlen loop (block 3)',
    3: 'the strlen loop\'s test: NewArgv[av] loaded as the tag, s_tag[0 + toIntS d7] read THROUGH THE DISPATCH (srcR_dispR: '
       'its index inside s1 or s2, so d7.toNat < 2^60), the poison join, the zero test: block 4 or block 5',
    4: 'd7 += 1 (bits), back to block 3',
    5: 'size += d7 + 1 (bits), then block 6',
    6: 'av += 1: the guard on av + 1 decided (0 ≤ av), the probe NewArgv[av] (so av < La), back to block 1',
    7: 'the size test (bits), split: block 9 or block 8',
    8: 'a constant test (`False`), SPLIT (its dead arm is still an obligation): block 9 or block 10',
    9: 'retval\'s NULL flag set, then the return (block 28)',
    10: 'the guard on 0 + 1 closed, the probe NewArgv[0] (so 0 < La), av := 1, to := 0, then block 11',
    11: 'NewArgv[av] loaded as from\'s TAG (so av < La), tested by `not[eq[v, 0]]` (SPLIT after the run), from := 0: block 12 '
        'or the exit, block 27 (each at every tag)',
    12: 'block 13',
    13: 'the unescape loop\'s test: from[0] read THROUGH THE DISPATCH, the poison join, the zero test: block 14 or block 23',
    14: 'from[0 + 0] read through the dispatch, tested against \'\\\\\': block 15 or block 20',
    15: 'from[+1] read through the dispatch, tested against 0: block 16 or block 20',
    16: 'from[+1] read through the dispatch, tested against \' \': block 20 or block 17',
    17: 'from[+1] read through the dispatch, tested 9 ≤ c: block 18 or block 19',
    18: 'from[+1] read through the dispatch, tested c ≤ 13: block 20 or block 19',
    19: 'from += 1 past the backslash: the guard decided (0 ≤ from), from\'s probe THROUGH THE DISPATCH (from < L1 or '
        'from < L2), then block 20',
    20: 'the room test on size − to (bits): block 21 or block 22',
    21: 'retval\'s NULL flag set, then the return (block 28)',
    22: '`*to++ = *from++`: the guard on from + 1 decided, from\'s probe and from\'s read THROUGH THE DISPATCH (each: from < L1 '
        'or from < L2), the poison join, the guard on to + 1 decided, call\'s probe at to (to < Lc), the store at call[to], '
        'back to block 13 at to + 1, from + 1',
    23: 'the room test on size − to (bits): block 24 or block 25',
    24: 'retval\'s NULL flag set, then the return (block 28)',
    25: '`*to++ = \' \'`: the guard on to + 1 decided, call\'s probe at to (to < Lc), the store, then block 26 at to + 1',
    26: 'av += 1: the guard decided (0 ≤ av), the probe NewArgv[av] (so av < La), back to block 11',
    27: '`*--to = 0`: the guard `to − 1 = 0` is not decidable (to = 1 and to ≥ 2 both reach it), so SPLIT by srcR_iteB before '
        'the stepper; each arm stores at call[to − 1], then the return (block 28) with retval := 0',
    28: 'the default, `return`: retval\'s NULL flag split, each arm a prim-free `ret`',
}


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


class Refuse(Exception):
    pass


def leaves(c, short, binds, out):
    """Every JUMP under c, with the letOp bindings in scope on its path (name -> (op, args))."""
    t = c[0]
    if t == 'app':
        out.append((c[2], dict(binds)))
    elif t == 'letE':
        leaves(c[1], short, binds, out)
        leaves(c[3], short, binds, out)
    elif t == 'letOp':
        op = c[1]
        b = dict(binds)
        b[str(c[3])] = (op if isinstance(op, str) else 'm:' + repr(op[1:])[:60], ', '.join(short(a) for a in c[2]))
        leaves(c[4], short, b, out)
    elif t == 'ite':
        leaves(c[2], short, binds, out)
        leaves(c[3], short, binds, out)


def tuple_items(a):
    items, x = [], a
    while x[0] == 'pair':
        items.append(x[1])
        x = x[2]
    items.append(x)
    return items


def render(k, i, atom, binds, short):
    s = short(atom)
    if s == 'x.%d' % i:
        return SLOTS[i - 1], None
    if i in CAPS:
        raise Refuse('block %d: cap slot x.%d changes to %s' % (k, i, s))
    if s in RENDER:
        return RENDER[s], None
    if s in binds:
        op, args = binds[s]
        if (s, op, args) in FREE_TAG:
            return 't', 'free'
        key = (s, op, args)
        if key in BOUND and BOUND[key] is not None:
            if s == 'add2':
                op2, args2 = binds['add']
                if ('add', op2, args2) not in BOUND:
                    raise Refuse('block %d: add2 operand add = %s %s' % (k, op2, args2))
            return BOUND[key], None
        raise Refuse('block %d slot x.%d: bound name %s = %s [%s] not in BOUND' % (k, i, s, op, args))
    raise Refuse('block %d slot x.%d: unrendered %s' % (k, i, s))


def derive():
    CP, BM = load('cut_planner'), load('block_map')
    reg = [p for p in CP.EXTRA if p[0] == NAME]
    if not reg:
        raise Refuse('%s not registered in cut_planner.EXTRA' % NAME)
    name, ll, flags, tl = reg[0]
    prog, info, same, n, sha, lname = CP.build(name, ll, flags, tl)
    if not same:
        raise Refuse('T does not regenerate %s byte for byte (CP1)' % tl)
    blocks = CP.blocks_of(prog, info)
    if len(blocks) != 29:
        raise Refuse('expected 29 blocks, found %d' % len(blocks))
    table = {}
    for k, lab, body in blocks:
        out = []
        leaves(body, BM.short, {}, out)
        succ = {}
        for atom, binds in out:
            items = tuple_items(atom)
            if len(items) != 14:
                raise Refuse('block %d: a jump tuple of %d items' % (k, len(items)))
            tgt = BM.short(items[0])
            if not (tgt.startswith('(') and tgt.endswith(',)')):
                raise Refuse('block %d: jump target %s' % (k, tgt))
            tgt = int(tgt[1:-2])
            if BM.short(items[13]) != '(0,)':
                raise Refuse('block %d: trailing slot %s' % (k, BM.short(items[13])))
            new, free = [], False
            for i in range(1, 13):
                v, f = render(k, i, items[i], binds, BM.short)
                free = free or f == 'free'
                if i not in CAPS:
                    new.append(v)
            st = (tuple(new), free)
            if tgt in succ and succ[tgt] != st:
                raise Refuse('block %d: two jumps to block %d with different states' % (k, tgt))
            succ[tgt] = st
        table[k] = (lab, succ)
    return table, (tl, n, sha)


def hyp(k, tgt, st):
    new, free = st
    fr = FRAME[tgt]
    body = '%s %s %d %s' % (fr, FARGS[fr], tgt, ' '.join(new))
    if k == 3 and tgt == 4:
        body = 's_d7.toNat < 2 ^ 60 → ' + body
    if free:
        body = '∀ t : Int, ' + body
    return '(H%d : %s)' % (tgt, body)


def discharge(k, tgt, st):
    new, free = st
    fr = FRAME[tgt]
    args = (['_'] if free else []) + ([] if not (k == 3 and tgt == 4) else
                                      ['(toNat_lt_of_disp s_d7 L1 L2 h601 h602 (by assumption))'])
    args += ['(by omega)'] * len(INTRO[fr]) + ['_', '(by assumption)']
    if tgt == 28:
        return 'jRU (w28R R NewArgv call s1 s2 %s _ (by assumption)) rfl rfl' % ' '.join(['_'] * len(STATE))
    return 'jRU (H%d %s) rfl rfl' % (tgt, ' '.join(args))


HEAD = '''/-
  STATUS-vir row 827 stage S3b (PREDICTIONS-UNESC-W-X86-S3B; GENERATED by tools/mk_unesc_w_s3b.py, do not edit): the stage-3
  FRAME of sudo set_cmnd's FIXED W twin (`SRU`: block k's entry is in range on every store with region map R; sWv's 12 slots,
  splitN 56, default 28) and its 29 block lemmas in CPS, each stepped by S3b0's `vrunRSNJGDR` (the dispatch with the read's
  region bound first, then S3a's dispatch, SrcGc's joins and every in-block rule). Every jump's target and new state was read
  from T's term by the generator (TL_unesc_w_fixed_mcvj.lean, %d B, sha256/12=%s). Regions (PLAN-UNESC-W-X86-S3 §3):
  SU1 0 ≤ av ≤ La (loop 1), SU2 that and 0 ≤ to ≤ Lc, 0 ≤ from ≤ 2^60 (the unescape loop), SU3 av and to (loop 2's head),
  SU4 to (the exit's `*--to`). Three tests no RSN rule takes are SPLIT by srcR_iteB: b1's and b11's tag test `not[eq[v, 0]]`
  (an Int prim on a loaded cell, after the run) and b27's `to − 1 = 0` (before it). The four loops are S2B/SrcUwL.lean's.
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's
  string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.
-/
import Brownfield.S2B.SrcDispR
import Brownfield.GreenUnescWJ

namespace Brownfield.SRCUW
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRU (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (k : Nat) (s_size s_d7 : BitVec 64)
    (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app WV.FatWv (WV.sWv k s_size s_d7 s_av s_to s_from s_retval NewArgv call s1 s2 s_retval_nul s_from_tag), σ)

/-- Loop 1's region: 0 ≤ av ≤ La. -/
def SU1 (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (La _Lc : Nat) (k : Nat) (s_size s_d7 : BitVec 64)
    (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int) : Prop :=
  0 ≤ s_av → s_av ≤ La → SRU R NewArgv call s1 s2 k s_size s_d7 s_av s_to s_from s_retval s_retval_nul s_from_tag

/-- The unescape loop's region: 0 ≤ av ≤ La, 0 ≤ to ≤ Lc, 0 ≤ from ≤ 2^60. -/
def SU2 (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (La Lc : Nat) (k : Nat) (s_size s_d7 : BitVec 64)
    (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int) : Prop :=
  0 ≤ s_av → s_av ≤ La → 0 ≤ s_to → s_to ≤ Lc → 0 ≤ s_from → s_from ≤ 1152921504606846976 →
    SRU R NewArgv call s1 s2 k s_size s_d7 s_av s_to s_from s_retval s_retval_nul s_from_tag

/-- Loop 2's head region: 0 ≤ av ≤ La, 0 ≤ to ≤ Lc. -/
def SU3 (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (La Lc : Nat) (k : Nat) (s_size s_d7 : BitVec 64)
    (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int) : Prop :=
  0 ≤ s_av → s_av ≤ La → 0 ≤ s_to → s_to ≤ Lc → SRU R NewArgv call s1 s2 k s_size s_d7 s_av s_to s_from s_retval s_retval_nul s_from_tag

/-- The exit's region: 0 ≤ to ≤ Lc. -/
def SU4 (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (_La Lc : Nat) (k : Nat) (s_size s_d7 : BitVec 64)
    (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int) : Prop :=
  0 ≤ s_to → s_to ≤ Lc → SRU R NewArgv call s1 s2 k s_size s_d7 s_av s_to s_from s_retval s_retval_nul s_from_tag

theorem goRU {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 WV.FatWv)) = some (.const (.int k)))
    (hb : (splitN 56 unesc_w_fixed_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 WV.FatWv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 WV.FatWv) := by hinr [WV.sWv])
    (hA : Atom.InR₂ a := by hinr [WV.sWv]) : SrcInRange (.app WV.FatWv a, σ) :=
  enterR k WV.wv_chain ha hv hb hI hA h

theorem goRRU {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 WV.FatWv)) = some (.const (.int 28)))
    (h : SrcInRange (((raiseT WV.dRetWv).subst 0 v).subst 0 WV.FatWv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 WV.FatWv) := by hinr [WV.sWv])
    (hA : Atom.InR₂ a := by hinr [WV.sWv]) : SrcInRange (.app WV.FatWv a, σ) := by
  rw [← WV.wv_default] at h
  exact enter_defaultR 28 WV.wv_chain ha hv rfl hI hA h

/-- A jump: its in-range fact tried STRUCTURALLY first, pairs split, only a prim reaching `hinr` (SrcWj1's `jRWn`). -/
theorem jRU {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app WV.FatWv a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | ((repeat' (first | exact inR_of_noPrim rfl | refine inR_pair ?_ ?_)); all_goals hinr [WV.sWv])) :
    SrcInRange (.app WV.FatWv a, σ) :=
  jumpR h ha ha' hA

/-- The strlen read's bound as d7's: the dispatch reads s_tag at `0 + toIntS d7` inside s1 or s2, both ≤ 2^60. -/
theorem toNat_lt_of_disp (x : BitVec 64) (L1 L2 : Nat) (h1 : L1 ≤ 1152921504606846976) (h2 : L2 ≤ 1152921504606846976)
    (h : ((0 : Int) ≤ 0 + x.toInt ∧ (0 : Int) + x.toInt < L1) ∨ ((0 : Int) ≤ 0 + x.toInt ∧ (0 : Int) + x.toInt < L2)) :
    x.toNat < 2 ^ 60 := by
  have hc := BitVec.toInt_eq_toNat_cond x
  show x.toNat < 1152921504606846976
  split at hc <;> omega

/-- Block 28 (%s): %s. -/
theorem w28R (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) %s :
    SRU R NewArgv call s1 s2 28 %s := by
  intro σ hσ
  refine goRRU rfl rfl ?_; unfold WV.dRetWv
  vrunRSNJGDR WV.FatWv_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, WV.FatWv_subst])

section
variable (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (La Lc L1 L2 : Nat)
    (hNA : R.lookup NewArgv = some La) (hCL : R.lookup call = some Lc) (hS1 : R.lookup s1 = some L1) (hS2 : R.lookup s2 = some L2)
    (hLa : La ≤ 2 ^ 60) (hLc : Lc ≤ 2 ^ 60) (hL1 : L1 ≤ 2 ^ 60) (hL2 : L2 ≤ 2 ^ 60)
include hNA hCL hS1 hS2 hLa hLc hL1 hL2
'''

NUMS = '''  have h60a : La ≤ 1152921504606846976 := hLa
  have h60c : Lc ≤ 1152921504606846976 := hLc
  have h601 : L1 ≤ 1152921504606846976 := hL1
  have h602 : L2 ≤ 1152921504606846976 := hL2
'''


ARM_NOTE = '''/-
  THE ARM (red first, PREDICTIONS-UNESC-W-X86-S3B; GENERATED by tools/mk_unesc_w_s3b.py --arm, do not edit): the module below
  with every stepper call S3a's `vrunRSNJGD` (srcR_disp: a dispatch's rest at every integer, NO bound) in place of S3b0's
  `vrunRSNJGDR`, in namespace Brownfield.SRCUWA. Nothing else differs (tools/mk_unesc_w_s3b.py emits both from one text).
-/
'''


def emit(table, meta, arm=False, profile=False):
    tl, n, sha = meta
    lab28 = table[28][0]
    head = HEAD % (n, sha, lab28, DOC[28], BINDERS, ' '.join(STATE))
    if profile:
        head = head.replace('import Brownfield.GreenUnescWJ\n',
                            'import Brownfield.GreenUnescWJ\nimport Mathlib.Util.CountHeartbeats\n\nset_option Elab.async false\n', 1)
        head = head.replace('/-- Block 28 (', '#count_heartbeats in\n/-- Block 28 (', 1)
        if head.count('#count_heartbeats in') != 1 or 'set_option Elab.async false' not in head:
            raise Refuse('--profile: the header anchors did not match')
    out = [head]
    for k in range(28):
        lab, succ = table[k]
        fr = FRAME[k]
        hs = [hyp(k, t, succ[t]) for t in sorted(succ) if t != 28]
        if profile:
            out.append('#count_heartbeats in')
        if k in BUDGET:
            out.append('set_option maxHeartbeats %d in' % BUDGET[k])
        out.append('/-- Block %d (%s): %s. -/' % (k, lab, DOC[k]))
        out.append('theorem w%dR %s' % (k, BINDERS))
        for h in hs:
            out.append('    ' + h)
        out.append('    : %s %s %d %s := by' % (fr, FARGS[fr], k, ' '.join(STATE)))
        out.append('  intro %s' % ' '.join(INTRO[fr] + ['σ', 'hσ']))
        out.append(NUMS.rstrip('\n'))
        if k == 27:
            out.append('  refine goRU 27 rfl rfl rfl ?_; (try vnorm WV.FatWv_subst)')
            out.append('  refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_ <;> vrunRSNJGDR WV.FatWv_subst')
        else:
            out.append('  refine goRU %d rfl rfl rfl ?_; vrunRSNJGDR WV.FatWv_subst' % k)
        if k in SPLIT_AFTER:
            out.append('  all_goals (try (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_))')
        ds = [discharge(k, t, succ[t]) for t in sorted(succ)]
        if len(ds) == 1:
            out.append('  all_goals exact ' + ds[0])
        else:
            out.append('  all_goals first')
            for d in ds:
                out.append('    | exact ' + d)
        out.append('')
    out.append('end')
    out.append('')
    out.append('end Brownfield.SRCUW')
    out.append('')
    for nm in ['toNat_lt_of_disp'] + ['w%dR' % k for k in range(29)]:
        out.append('#print axioms Brownfield.SRCUW.%s' % nm)
    text = '\n'.join(out) + '\n'
    if arm:
        n_step = text.count('vrunRSNJGDR WV.FatWv_subst')
        text = text.replace('vrunRSNJGDR WV.FatWv_subst', 'vrunRSNJGD WV.FatWv_subst')
        text = text.replace('Brownfield.SRCUW', 'Brownfield.SRCUWA')
        if n_step != len(table) or 'vrunRSNJGDR WV' in text:
            raise Refuse('--arm: %d stepper calls replaced (%d expected, one per block)' % (n_step, len(table)))
        text = ARM_NOTE + text
    return text


def main(argv):
    arm, profile = '--arm' in argv[2:], '--profile' in argv[2:]
    if (len(argv) < 2 or argv[1] in ('-h', '--help') or len(argv) != 2 + arm + profile):
        print(__doc__)
        return 2
    try:
        table, meta = derive()
    except Refuse as e:
        print('REFUSED: %s' % e)
        return 5
    except Exception as e:  # cut_planner's own Refuse
        print('REFUSED: %s' % e)
        return 5
    if argv[1] == '--print':
        for k in range(29):
            lab, succ = table[k]
            print('b%d %s -> %s' % (k, lab, '; '.join('%d%s(%s)' % (t, '[∀t]' if succ[t][1] else '', ' '.join(succ[t][0]))
                                                 for t in sorted(succ))))
        return 0
    path = argv[1]
    if os.path.exists(path):
        print('REFUSED: %s exists' % path)
        return 2
    try:
        text = emit(table, meta, arm, profile)
    except Refuse as e:
        print('REFUSED: %s' % e)
        return 5
    with open(path, 'x') as f:
        f.write(text)
    print('wrote %s' % path)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
