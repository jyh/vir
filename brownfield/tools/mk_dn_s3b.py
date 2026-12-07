#!/usr/bin/env python3
"""mk_dn_s3b.py — STATUS-vir row 850 stage S3b: the stage-3 FRAME of musl v1.1.2 __dn_expand's hardened term and its 32 block
lemmas, GENERATED from T's term (RESULTS-DN-X86-S3P's five design points; tools/mk_unesc_w_s3b.py the template, re-aimed).

usage: python3 -I tools/mk_dn_s3b.py OUT.lean [--arm] [--profile]   (any cwd; OUT is refused if it exists)
       python3 -I tools/mk_dn_s3b.py --print                        (the derived jump table only)
  --arm      THE ARM (red first): b3's and b15's sext bound stated at the `signExtend 64` spelling (`sxB`, the probe's fact)
             in place of the stepper's WPair spelling (`sxBP`), namespace Brownfield.SRCDNA. Nothing else differs.
  --profile  `set_option Elab.async false` after the imports and `#count_heartbeats in` BEFORE each block lemma's docstring
             (and before a BUDGET line), card count-heartbeats-async: a reading is elaboration and kernel.

What is DERIVED from T (cut_planner.build + blocks_of, refused unless T regenerates TL_dn_expand_fixed_mcvj.lean byte for byte,
CP1): every block's jump targets and each target's new state, slot by slot, from the JUMP tuples T wrote. A slot's new value
is the name of the slot it copies (`x.m`), a closed constant, `p + 1` / `da + 1`, or a FREE value (taken at every value by the
target's hypothesis, its `_` assigned at the jump by `rfl`) keyed by (block, slot, the exact text block_map renders), so a
re-aimed op is REFUSED (rc 5), never guessed. The caps (x.12 base, x.13 dest) and x.15 end, x.16 src must be unchanged by
every jump, and x.7 / x.8 (end.addr, src.addr) must copy them; two leaves of one block jumping to one target with different
states are refused.
What is HAND-WRITTEN here (the design, RESULTS-DN-X86-S3P §"What S3b takes"): the regions (FRAME), DOC, b3's and b15's sext
bound (`sxBP`), the splits after the run (b3 two levels, b9, b15), srcR_mopW at b17 and b21, vrunRSNJS at b23, b7 decided by
cases at a ghost iv and b29 stepped by srcR_mop with addNsw2 (both hand-written lemmas), b31 by goRRD, and BUDGET.
ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = 'dn_v2_j'
NBLK = 32
# sDn's slots after the tag, in T's order (x.1 .. x.16): name, kind
SLOTS = {1: ('s_space', 'b'), 2: ('s_retval', 'b'), 3: ('s_space_addr', 'b'), 4: ('s_len', 'b'), 5: ('s_i', 'b'),
         6: ('s_j', 'b'), 7: ('en', 'i'), 8: ('src', 'i'), 9: ('p', 'i'), 10: ('dend', 'i'), 11: ('da', 'i'),
         12: ('base', 'cap'), 13: ('dest', 'cap'), 14: ('s_cond', 'b'), 15: ('s_end', 'i'), 16: ('s_src', 'i')}
STATE_SLOTS = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]       # the frame's state (caps and x.15/x.16 are section variables)
FIXED = {12: 'base', 13: 'dest', 15: 's_end', 16: 's_src'}  # unchanged by every jump
COPY_OF = {7: 15, 8: 16}                                     # after block 0, end.addr = end and src.addr = src
BIND0 = '(s_space s_retval s_space_addr s_len s_i s_j : BitVec 32) (en src p dend da : Int) (s_cond : BitVec 32)'
BIND = '(s_space s_retval s_space_addr s_len s_i s_j : BitVec 32) (p dend da : Int) (s_cond : BitVec 32)'

# FREE values: (block, slot, block_map's text) -> (binder, type). The target's hypothesis takes the slot at EVERY value.
FREE = {(3, 10, 'add[x.11, add.ptr_ix]'): ('d', 'Int'),        # dend := dest.addr + toIntS (sext cond)
        (11, 6, 'or'): ('y', 'BitVec 32'),                    # j := ((p[0] & 63) << 8) | p[1]
        (12, 4, 'conv23'): ('y', 'BitVec 32'),                # len := trunc (p + 2 − src)
        (15, 9, 'add[(0,), add.ptr34_ix]'): ('q', 'Int'),      # p := 0 + toIntS (sext j)
        (17, 6, 'add'): ('y', 'BitVec 32'),                   # j := chk addNsw (zext b) 1 (srcR_mopW: every word)
        (21, 6, 'dec'): ('y', 'BitVec 32'),                   # j := chk addNsw j (−1) (srcR_mopW)
        (25, 4, 'conv69'): ('y', 'BitVec 32')}                # len := trunc (p + 1 − src)
ADD1 = {'add[x.9, (1,)]': '(p + 1)', 'add[x.11, (1,)]': '(da + 1)'}

# Regions. RD: −2^60 ≤ p ≤ 2^60, −2^61 ≤ dend ≤ 2^61, 0 ≤ da ≤ Ld. RP: RD with 0 ≤ p, on the copy path b17–b23 only (b22's
# and b23's guard `p + 1 = 0` is DECIDED from it; b16's read of base[p] establishes it). SRD: none (the entry, and the blocks
# whose only successor is the return). b7 and b29 are RD at a ghost iv (hand-written). p is not ≥ 0 at the loop head: b15's
# then-arm sets p := 0 + ix with no fact that ix = 0 (srcR_iteB hands its arms no branch fact).
SRD_BLOCKS = {0, 5, 10, 14, 19, 26, 30, 31}
RP_BLOCKS = {17, 18, 20, 21, 22, 23}
FRAME = {k: ('SRD' if k in SRD_BLOCKS else 'RP' if k in RP_BLOCKS else 'RD') for k in range(NBLK)}
INTRO = {'SRD': [], 'RD': ['hp0', 'hpL', 'hd0', 'hdL', 'ha0', 'haL'], 'RP': ['hp0', 'hpL', 'hd0', 'hdL', 'ha0', 'haL']}
PREM = {9: ('hp0', 'hpL'), 10: ('hd0', 'hdL'), 11: ('ha0', 'haL')}
FARGS = {'SRD': 'R base dest s_end s_src', 'RD': 'R base dest s_end s_src Ld', 'RP': 'R base dest s_end s_src Ld'}

SXB = {3: 's_cond', 15: 's_j'}                 # the sext bound in context before the run (design point 1)
SPLITS = {3: 2, 9: 1, 15: 1}                  # srcR_iteB after the run (design point 4), then the run again
MOPW = {17, 21}                               # srcR_mopW at the stop (design point 3)
SEL = {23}                                    # vrunRSNJS (the two selects; XP10: 4 jumps)
HAND = {7, 29, 31}                            # hand-written lemmas (the ghost iv; the default)
# A DISCLOSED budget at a MEASURED need (card heartbeats-per-decl): set by dated ADDENDUM from the arm's profile, or none.
# ADDENDUM 1 (2026-12-07, PREDICTIONS-DN-X86-S3B, after bf-967): S3B-2p's rule, max(400,000, reading × 1.2 rounded up to the
# next 100,000), over the three readings above 180,000: d3R 310,992 (a red run), d22R 236,184, d23R 605,341.
BUDGET = {3: 400000, 22: 400000, 23: 800000}

DOC = {
    0: '`254 < space` (a constant test, split): block 1 or block 2, with retval 0, len 0, i 0, j 0, end.addr := end, '
       'src.addr := src, p := src, dend 0, dest.addr 0',
    1: 'cond := 254, then block 3',
    2: 'cond := space, then block 3',
    3: 'cond.end: dend := dest.addr + toIntS (sext cond) (its bound from `sxBP`, the stepper\'s spelling); the guard '
       '`dend = 0` SPLIT after the run, dest\'s probe at dend − 1 in its else arm, then `p = end` SPLIT: block 5 or block 4, '
       'with len := −1',
    4: 'base[p] read, its poison join, the zero test (split): block 6 or block 5',
    5: 'retval := −1, the return (block 31)',
    6: 'i := 0, then the outer loop\'s test (block 7)',
    8: 'base[p] read, its poison join, `b & 192` tested (split): block 9 or block 16',
    9: '`p + 1 = end` SPLIT after the run: block 10 or block 11',
    10: 'retval := −1, the return (block 31)',
    11: 'base[p] and base[p + 1] read, two poison joins, `chk shl … 8` stepped (srcR_mop), j := the pointer\'s offset, '
        '`len < 0` (split): block 12 or block 13, at EVERY j',
    12: 'len := trunc (p + 2 − src), then block 13, at EVERY len',
    13: '`end − 0 ≤ sext j` (split): block 14 or block 15',
    14: 'retval := −1, the return (block 31)',
    15: 'p := 0 + toIntS (sext j) (its bound from `sxBP`); the guard `p = 0` SPLIT after the run, base\'s probe at p − 1 in '
        'its else arm: block 28, at EVERY p',
    16: 'base[p] read, its poison join, the zero test (split): block 17 or block 24',
    17: 'base[p] re-read, its poison join, j := chk addNsw (zext b) 1 by srcR_mopW (every word), `end − p ≤ sext j` (split): '
        'block 19 or block 18, at EVERY j',
    18: '`dend − dest.addr < sext j` (split): block 19 or block 20',
    19: 'retval := −1, the return (block 31)',
    20: 'block 21',
    21: 'the copy loop\'s test: j := chk addNsw j (−1) by srcR_mopW (every word), `j ≠ 0` (split): block 22 or block 23, at '
        'EVERY j',
    22: '`*dest++ = *++p`: the guard `p + 1 = 0` decided (0 ≤ p), base\'s probe at p and read at p + 1, the poison join, the '
        'guard `dest.addr + 1 = 0` decided, dest\'s probe at dest.addr, the store: block 21 at p + 1, dest.addr + 1',
    23: 'b22\'s shape with two selects (vrunRSNJS: each splits its continuation, 4 jumps): the label\'s terminator stored: '
        'block 27 at p + 1, dest.addr + 1',
    24: '`len < 0` (split): block 25 or block 26',
    25: 'len := trunc (p + 1 − src), then block 26, at EVERY len',
    26: 'retval := len, the return (block 31)',
    27: 'block 28',
    28: 'block 29',
    30: 'retval := −1, the return (block 31)',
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


def slot_name(k, m):
    """The name slot x.m carries in block k's lemma (x.7, x.8 are end and src after block 0)."""
    if k != 0 and m in COPY_OF:
        return FIXED[COPY_OF[m]]
    if m in FIXED:
        return FIXED[m]
    return SLOTS[m][0]


def render(k, m, s):
    """Slot x.m's new value at a jump of block k, from block_map's text s: (text, free binder or None)."""
    if (k, m, s) in FREE:
        b, ty = FREE[(k, m, s)]
        return b, (b, ty)
    if (k, m, s) == (29, 5, 'add73'):          # the checked i + 2: d29R (hand-written) states it as ofInt 32 (iv + 2)
        return 'add73', None
    if s.startswith('x.'):
        return slot_name(k, int(s[2:])), None
    kind = SLOTS[m][1]
    if kind == 'b' and s.startswith('(32, ') and s.endswith(')'):
        return '(BitVec.ofNat 32 %d)' % int(s[5:-1]), None
    if kind == 'i' and s.startswith('(') and s.endswith(',)'):
        n = int(s[1:-2])
        return (str(n) if n >= 0 else '(%d)' % n), None
    if s in ADD1:
        return ADD1[s], None
    raise Refuse('block %d slot x.%d: unrendered %s' % (k, m, s))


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
    if len(blocks) != NBLK:
        raise Refuse('expected %d blocks, found %d' % (NBLK, len(blocks)))
    table, used = {}, set()
    for k, lab, body in blocks:
        out = []
        leaves(body, BM.short, {}, out)
        succ = {}
        for atom, _binds in out:
            items = tuple_items(atom)
            if len(items) != 18:
                raise Refuse('block %d: a jump tuple of %d items' % (k, len(items)))
            tgt = BM.short(items[0])
            if not (tgt.startswith('(') and tgt.endswith(',)')):
                raise Refuse('block %d: jump target %s' % (k, tgt))
            tgt = int(tgt[1:-2])
            if BM.short(items[17]) != '(0,)':
                raise Refuse('block %d: trailing slot %s' % (k, BM.short(items[17])))
            vals, frees = {}, []
            for m in range(1, 17):
                s = BM.short(items[m])
                if m in FIXED:
                    if s != 'x.%d' % m:
                        raise Refuse('block %d: fixed slot x.%d changes to %s' % (k, m, s))
                    continue
                v, f = render(k, m, s)
                if f:
                    frees.append(f)
                    used.add((k, m, s))
                if m in COPY_OF and v != FIXED[COPY_OF[m]]:
                    raise Refuse('block %d: x.%d is %s, not %s' % (k, m, v, FIXED[COPY_OF[m]]))
                vals[m] = v
            st = (tuple(vals[m] for m in STATE_SLOTS), tuple(frees))
            if tgt in succ and succ[tgt] != st:
                raise Refuse('block %d: two jumps to block %d with different states' % (k, tgt))
            succ[tgt] = st
        table[k] = (lab, succ)
    if used != set(FREE):
        raise Refuse('FREE keys not met in T: %s' % sorted(set(FREE) - used))
    check_hand(table)
    return table, (tl, n, sha)


def own_state(k):
    return tuple(slot_name(k, m) for m in STATE_SLOTS)


def check_hand(table):
    """The hand-written lemmas' assumptions, read from the derived table: b7 jumps to 8 and 30 with its own state; b29 to 7
    with only i changed (to `add73`, the checked i + 2); b6 to 7 with i := 0; b31 has no jump (the default)."""
    own7 = own_state(7)
    if table[7][1] != {8: (own7, ()), 30: (own7, ())}:
        raise Refuse('block 7: jumps %s' % table[7][1])
    s29 = table[29][1]
    want = list(own_state(29))
    want[STATE_SLOTS.index(5)] = 'add73'
    if s29 != {7: (tuple(want), ())}:
        raise Refuse('block 29: jumps %s' % s29)
    if table[31][1]:
        raise Refuse('block 31: has jumps')
    if set(table[6][1]) != {7} or table[6][1][7][0][STATE_SLOTS.index(5)] != '(BitVec.ofNat 32 0)':
        raise Refuse('block 6: %s' % table[6][1])


def state_text(st):
    return ' '.join(st)


def hyp(k, tgt, st):
    vals, frees = st
    fr = FRAME[tgt]
    body = '%s %s %d %s' % (fr, FARGS[fr], tgt, state_text(vals))
    if frees:
        body = '∀ %s, %s' % (' '.join('(%s : %s)' % f for f in frees), body)
    return '(H%d : %s)' % (tgt, body)


def prem_args(k, tgt, st):
    """The target region's premises: the hypothesis's own name where the slot is unchanged and the source is RD, else omega."""
    vals, _ = st
    if FRAME[tgt] == 'SRD':
        return []
    own = own_state(k)
    out = []
    for m in (9, 10, 11):
        i = STATE_SLOTS.index(m)
        same_prop = FRAME[k] == FRAME[tgt] if m == 9 else FRAME[k] != 'SRD'
        if same_prop and vals[i] == own[i]:
            out += list(PREM[m])
        else:
            out += ['(by omega)', '(by omega)']
    return out


def discharge(k, tgt, st):
    vals, frees = st
    if tgt == 31:
        return 'jRD (d31R R base dest s_end s_src %s _ (by assumption)) rfl rfl' % ' '.join(['_'] * len(STATE_SLOTS))
    args = ['_'] * len(frees) + prem_args(k, tgt, st) + ['_', '(by assumption)']
    return 'jRD (H%d %s) rfl rfl' % (tgt, ' '.join(args))


HEAD = '''/-
  STATUS-vir row 850 stage S3b (PREDICTIONS-DN-X86-S3B; GENERATED by tools/mk_dn_s3b.py, do not edit): the stage-3 FRAME of
  musl v1.1.2 __dn_expand's hardened term (`SRD`: block k's entry is in range on every store with region map R; sDn's 16 slots,
  splitN 62, default 31) and its 32 block lemmas in CPS. Every jump's target and new state was read from T's term by the
  generator (TL_dn_expand_fixed_mcvj.lean, %d B, sha256/12=%s). The regions: RD, −2^60 ≤ p ≤ 2^60, −2^61 ≤ dend ≤ 2^61,
  0 ≤ dest.addr ≤ Ld; RP, RD with 0 ≤ p (the copy path b17–b23, from b16's read); end.addr and src.addr are `s_end` and
  `s_src` after block 0, with 0 ≤ src ≤ end ≤ 65,535 (B1, MsgLen) and Lb, Ld ≤ 2^60 as section hypotheses. Three tests no RSN rule takes are SPLIT by srcR_iteB after the
  run (b3 two levels, b9, b15), with the sext bound in context at the stepper's spelling (`sxBP`); two checked adds of a free
  word step by srcR_mopW (b17, b21); b23's two selects by vrunRSNJS. The outer loop's counter i is `ofInt 32 iv` at a ghost iv
  in b7 (decided by cases, L2's `sx_slt`) and b29 (srcR_mop with L2's `addNsw2`). The loops are S2B/SrcDnL.lean's.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnJ3
import Brownfield.S2B.SrcSel
import Brownfield.S2B.SrcRW

namespace Brownfield.SRCDN
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRD (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (k : Nat)
    (s_space s_retval s_space_addr s_len s_i s_j : BitVec 32) (en src p dend da : Int) (s_cond : BitVec 32) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app DNV.FatDn (DNV.sDn k s_space s_retval s_space_addr s_len s_i s_j en src p dend da
    base dest s_cond s_end s_src), σ)

/-- The region: −2^60 ≤ p ≤ 2^60, −2^61 ≤ dend ≤ 2^61, 0 ≤ dest.addr ≤ Ld. -/
def RD (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Ld : Nat) (k : Nat)
    (s_space s_retval s_space_addr s_len s_i s_j : BitVec 32) (en src p dend da : Int) (s_cond : BitVec 32) : Prop :=
  -1152921504606846976 ≤ p → p ≤ 1152921504606846976 → -2305843009213693952 ≤ dend → dend ≤ 2305843009213693952 → 0 ≤ da →
    da ≤ (Ld : Int) → SRD R base dest s_end s_src k s_space s_retval s_space_addr s_len s_i s_j en src p dend da s_cond

/-- The copy path's region (b17–b23): RD with 0 ≤ p, from b16's read of base[p]. -/
def RP (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Ld : Nat) (k : Nat)
    (s_space s_retval s_space_addr s_len s_i s_j : BitVec 32) (en src p dend da : Int) (s_cond : BitVec 32) : Prop :=
  0 ≤ p → p ≤ 1152921504606846976 → -2305843009213693952 ≤ dend → dend ≤ 2305843009213693952 → 0 ≤ da → da ≤ (Ld : Int) →
    SRD R base dest s_end s_src k s_space s_retval s_space_addr s_len s_i s_j en src p dend da s_cond

theorem goRD {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 DNV.FatDn)) = some (.const (.int k)))
    (hb : (splitN 62 dn_expand_fixed_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 DNV.FatDn, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 DNV.FatDn) := by hinr [DNV.sDn])
    (hA : Atom.InR₂ a := by hinr [DNV.sDn]) : SrcInRange (.app DNV.FatDn a, σ) :=
  enterR k DNV.dn_chain ha hv hb hI hA h

theorem goRRD {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 DNV.FatDn)) = some (.const (.int 31)))
    (h : SrcInRange (((raiseT DNV.dRetDn).subst 0 v).subst 0 DNV.FatDn, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 DNV.FatDn) := by hinr [DNV.sDn])
    (hA : Atom.InR₂ a := by hinr [DNV.sDn]) : SrcInRange (.app DNV.FatDn a, σ) := by
  rw [← DNV.dn_default] at h
  exact enter_defaultR 31 DNV.dn_chain ha hv rfl hI hA h

/-- A jump: its in-range fact tried STRUCTURALLY first, pairs split, only a prim reaching `hinr` (SrcUw's `jRU`). -/
theorem jRD {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app DNV.FatDn a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | ((repeat' (first | exact inR_of_noPrim rfl | refine inR_pair ?_ ?_)); all_goals hinr [DNV.sDn])) :
    SrcInRange (.app DNV.FatDn a, σ) :=
  jumpR h ha ha' hA

/-- An i32 slot widened by `sext` to 64 bits keeps its i32 bounds (the probe's `sxB`). -/
theorem sxB (x : BitVec 32) : -2147483648 ≤ (x.signExtend 64).toInt ∧ (x.signExtend 64).toInt < 2147483648 := by
  rw [DNV.sxI]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  omega

/-- sxB at the stage-3 stepper's spelling of `toIntS 64 (sext 32 64 x)`, IMPLICITS INCLUDED (RESULTS-DN-X86-S3P design point 1;
  ADDENDUM 2: Sig2's `sext p` elaborates `@BitVec.signExtend p.lo.n p.hi.n a` and `toIntS w` gives `@BitVec.toInt w.n a`; the
  printed form `(BitVec.signExtend WPair.p32_64.hi.n x).toInt` hides both, and bf-968 read the pin's spelling as a second atom). -/
theorem sxBP (x : BitVec 32) :
    -2147483648 ≤ @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x) ∧
    @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x) < 2147483648 := sxB x

/-- Block 31 (%s): the default, `ret retval` (prim-free). -/
theorem d31R (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) %s :
    SRD R base dest s_end s_src 31 %s := by
  intro σ hσ
  refine goRRD rfl rfl ?_; unfold DNV.dRetDn
  vrunRSNJ DNV.FatDn_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, DNV.FatDn_subst])

section
variable (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Lb Ld : Nat)
    (hB : R.lookup base = some Lb) (hD : R.lookup dest = some Ld) (hLb : Lb ≤ 2 ^ 60) (hLd : Ld ≤ 2 ^ 60)
    (hE0 : 0 ≤ s_end) (hE1 : s_end ≤ 65535) (hS0 : 0 ≤ s_src) (hS1 : s_src ≤ s_end)
include hB hD hLb hLd hE0 hE1 hS0 hS1
'''

NUMS = '''  have h60b : Lb ≤ 1152921504606846976 := hLb
  have h60d : Ld ≤ 1152921504606846976 := hLd'''

D7 = '''/-- Block 7 (%s): the outer loop's test `sext i < end − 0` at i = ofInt 32 iv, 0 ≤ iv ≤ end + 1, DECIDED by cases
  (L2's `sx_slt`; XP3): block 8 when iv < end (the fact handed on), else block 30. -/
theorem d7R (s_space s_retval s_space_addr s_len : BitVec 32) (iv : Int) (s_j : BitVec 32) (p dend da : Int)
    (s_cond : BitVec 32)
    (H8 : iv < s_end → RD R base dest s_end s_src Ld 8 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j s_end s_src
      p dend da s_cond)
    (H30 : SRD R base dest s_end s_src 30 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j s_end s_src p dend da
      s_cond) :
    0 ≤ iv → iv ≤ s_end + 1 → RD R base dest s_end s_src Ld 7 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j
      s_end s_src p dend da s_cond := by
  intro hi0 hie hp0 hpL hd0 hdL ha0 haL σ hσ
%s
  refine goRD 7 rfl rfl rfl ?_; vnorm DNV.FatDn_subst
  iterate 3 (vstepRSNJ; try vnorm DNV.FatDn_subst)
  by_cases hlt : iv < s_end
  · refine srcR_ite_true rfl (congrArg some ((DNV.sx_slt (by omega) (by omega) (by omega) (by omega)).trans
      (decide_eq_true (by omega)))) (inR_of_noPrim rfl) ?_
    (try vnorm DNV.FatDn_subst)
    exact jRD (H8 hlt hp0 hpL hd0 hdL ha0 haL _ (by assumption)) rfl rfl
  · refine srcR_ite_false rfl (congrArg some ((DNV.sx_slt (by omega) (by omega) (by omega) (by omega)).trans
      (decide_eq_false (by omega)))) (inR_of_noPrim rfl) ?_
    (try vnorm DNV.FatDn_subst)
    exact jRD (H30 _ (by assumption)) rfl rfl
'''

D29 = '''/-- Block 29 (%s): `i := chk addNsw i 2` at i = ofInt 32 iv, iv < end, stepped by srcR_mop with L2's `addNsw2` (XP4):
  block 7 at ofInt 32 (iv + 2). -/
theorem d29R (s_space s_retval s_space_addr s_len : BitVec 32) (iv : Int) (s_j : BitVec 32) (p dend da : Int)
    (s_cond : BitVec 32)
    (H7 : 0 ≤ iv + 2 → iv + 2 ≤ s_end + 1 → RD R base dest s_end s_src Ld 7 s_space s_retval s_space_addr s_len
      (BitVec.ofInt 32 (iv + 2)) s_j s_end s_src p dend da s_cond) :
    0 ≤ iv → iv < s_end → RD R base dest s_end s_src Ld 29 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j
      s_end s_src p dend da s_cond := by
  intro hi0 hlt hp0 hpL hd0 hdL ha0 haL σ hσ
%s
  refine goRD 29 rfl rfl rfl ?_; vnorm DNV.FatDn_subst
  refine srcR_mop (vs := [.const (.bits .w32 (BitVec.ofInt 32 iv)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 2))])
    (c := .bits .w32 (BitVec.ofInt 32 (iv + 2))) rfl
    (by rw [constsOf_two, Option.bind_some]; exact DNV.addNsw2 hi0 (by omega)) (inRL_of_noPrim rfl) ?_
  vrunRSNJ DNV.FatDn_subst
  all_goals exact jRD (H7 (by omega) (by omega) hp0 hpL hd0 hdL ha0 haL _ (by assumption)) rfl rfl
'''

ARM_NOTE = '''/-
  THE ARM (red first, PREDICTIONS-DN-X86-S3B; GENERATED by tools/mk_dn_s3b.py --arm, do not edit): the module below with b3's
  and b15's sext bound stated at the `signExtend 64` spelling (`sxB`, the probe's fact) in place of the stage-3 stepper's
  WPair spelling (`sxBP`), in namespace Brownfield.SRCDNA. Nothing else differs (tools/mk_dn_s3b.py emits both from one text).
-/
'''


def block(k, lab, succ):
    fr = FRAME[k]
    hs = [hyp(k, t, succ[t]) for t in sorted(succ) if t != 31]
    out = ['/-- Block %d (%s): %s. -/' % (k, lab, DOC[k])]
    out.append('theorem d%dR %s' % (k, BIND0 if k == 0 else BIND))
    for h in hs:
        out.append('    ' + h)
    out.append('    : %s %s %d %s := by' % (fr, FARGS[fr], k, state_text(own_state(k))))
    out.append('  intro %s' % ' '.join(INTRO[fr] + ['σ', 'hσ']))
    out.append(NUMS)
    if k in SXB:
        out.append('  obtain ⟨hc1, hc2⟩ := sxBP %s' % SXB[k])
    step = 'vrunRSNJS' if k in SEL else 'vrunRSNJ'
    out.append('  refine goRD %d rfl rfl rfl ?_; %s DNV.FatDn_subst' % (k, step))
    for _ in range(SPLITS.get(k, 0)):
        out.append('  all_goals (try (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_))')
        out.append('  all_goals vrunRSNJ DNV.FatDn_subst')
    if k in MOPW:
        out.append('  all_goals (refine Brownfield.SRW.srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_))')
        out.append('  all_goals vrunRSNJ DNV.FatDn_subst')
    ds = [discharge(k, t, succ[t]) for t in sorted(succ)]
    if len(ds) == 1:
        out.append('  all_goals exact ' + ds[0])
    else:
        out.append('  all_goals first')
        for d in ds:
            out.append('    | exact ' + d)
    return out


def emit(table, meta, arm=False, profile=False):
    tl, n, sha = meta
    head = HEAD % (n, sha, table[31][0], BIND0, state_text(own_state(0)))
    if profile:
        head = head.replace('import Brownfield.S2B.SrcRW\n',
                            'import Brownfield.S2B.SrcRW\nimport Mathlib.Util.CountHeartbeats\n\nset_option Elab.async false\n', 1)
        if 'set_option Elab.async false' not in head:
            raise Refuse('--profile: the header anchor did not match')
    out = [head]
    for k in range(31):
        lab, succ = table[k]
        if profile:
            out.append('#count_heartbeats in')
        if k in BUDGET:
            out.append('set_option maxHeartbeats %d in' % BUDGET[k])
        if k == 7:
            out.append(D7 % (lab, NUMS))
        elif k == 29:
            out.append(D29 % (lab, NUMS))
        else:
            out.extend(block(k, lab, succ))
            out.append('')
    out.append('end')
    out.append('')
    out.append('end Brownfield.SRCDN')
    out.append('')
    for nm in ['sxB', 'sxBP', 'goRD', 'goRRD', 'jRD'] + ['d%dR' % k for k in range(NBLK)]:
        out.append('#print axioms Brownfield.SRCDN.%s' % nm)
    text = '\n'.join(out) + '\n'
    if arm:
        n_sx = text.count('obtain ⟨hc1, hc2⟩ := sxBP ')
        text = text.replace('obtain ⟨hc1, hc2⟩ := sxBP ', 'obtain ⟨hc1, hc2⟩ := sxB ')
        text = text.replace('Brownfield.SRCDN', 'Brownfield.SRCDNA')
        if n_sx != len(SXB) or 'obtain ⟨hc1, hc2⟩ := sxBP' in text:
            raise Refuse('--arm: %d sext facts replaced (%d expected)' % (n_sx, len(SXB)))
        text = ARM_NOTE + text
    return text


def main(argv):
    arm, profile = '--arm' in argv[2:], '--profile' in argv[2:]
    if len(argv) < 2 or argv[1] in ('-h', '--help') or len(argv) != 2 + arm + profile:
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
        for k in range(NBLK):
            lab, succ = table[k]
            print('b%d %s [%s] -> %s' % (k, lab, FRAME[k], '; '.join(
                '%d%s(%s)' % (t, ('[∀%s]' % ','.join(f[0] for f in succ[t][1])) if succ[t][1] else '',
                              ' '.join(succ[t][0])) for t in sorted(succ))))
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
