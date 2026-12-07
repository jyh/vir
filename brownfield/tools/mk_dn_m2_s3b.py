#!/usr/bin/env python3
"""mk_dn_m2_s3b.py — STATUS-vir row 874 stage S3b: the stage-3 FRAME of the agent-written musl fix M2's hardened term and its 28
block lemmas, GENERATED from T's term (tools/mk_dn_s3b.py, v1.1.2's, the template, re-aimed; RESULTS-DN-M2-X86-S3P's design).

usage: python3 -I tools/mk_dn_m2_s3b.py OUT.lean [--arm] [--profile]   (any cwd; OUT is refused if it exists)
       python3 -I tools/mk_dn_m2_s3b.py --print                        (the derived jump table only)
  --arm      THE ARM (red first): b13's sext bound stated at the `signExtend 64` spelling (`sxB`, v1.1.2's probe fact) in place
             of the stepper's WPair spelling (`sxBP`), namespace Brownfield.SRCDNM2A. Nothing else differs.
  --profile  `set_option Elab.async false` after the imports and `#count_heartbeats in` BEFORE each block lemma's docstring
             (and before a BUDGET line), card count-heartbeats-async: a reading is elaboration and kernel.

What is DERIVED from T (cut_planner.build + blocks_of, refused unless T regenerates TL_dn_expand_m2_mcvj.lean byte for byte,
CP1): every block's jump targets and each target's new state, slot by slot, from the JUMP tuples T wrote. A slot's new value
is the name of the slot it copies (`x.m`), a closed constant, `p + 1` / `da + 1`, a FREE value (taken at every value by the
target's hypothesis, its `_` assigned at the jump by `rfl`) keyed by (block, slot, the exact text block_map renders), or b13's
WRITTEN value (VALUE, below), so a re-aimed op is REFUSED (rc 5), never guessed. The caps (x.10 base, x.11 dest) and x.12 end,
x.13 src must be unchanged by every jump, and x.6 / x.7 (end.addr, src.addr) must copy them; two leaves of one block jumping to
one target with different states are refused.
What is HAND-WRITTEN here (the design, RESULTS-DN-M2-X86-S3P §"What S3b takes"): the regions (FRAME), DOC, b13's sext bound
(`sxBP`), the splits after the run (b2, b7, b13), srcR_mopW at b15, b18 and b19, vrunRSNJS at b21, `sleY` and b11 DECIDED by
cases (`d11R`, its b13 continuation handed ¬ p ≤ j.toInt), b13's b26 continuation stated AT the value it writes (not ∀ q),
b27 by goRRD, and BUDGET. M2's outer loop has no counter: v1.1.2's ghost-iv lemmas d7R/d29R have no twin here.
ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
"""
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NAME = 'dn_m2_j'
NBLK = 28
# sDn1's slots after the tag, in T's order (x.1 .. x.13): name, kind (GreenDn1H.lean:39)
SLOTS = {1: ('s_space', 'b'), 2: ('s_retval', 'b'), 3: ('s_space_addr', 'b'), 4: ('s_len', 'b'), 5: ('s_j', 'b'),
         6: ('ea', 'i'), 7: ('sa', 'i'), 8: ('p', 'i'), 9: ('da', 'i'), 10: ('base', 'cap'), 11: ('dest', 'cap'),
         12: ('s_end', 'i'), 13: ('s_src', 'i')}
STATE_SLOTS = [1, 2, 3, 4, 5, 6, 7, 8, 9]                   # the frame's state (caps and x.12/x.13 are section variables)
FIXED = {10: 'base', 11: 'dest', 12: 's_end', 13: 's_src'}  # unchanged by every jump
COPY_OF = {6: 12, 7: 13}                                     # after block 0, end.addr = end and src.addr = src
BIND0 = '(s_space s_retval s_space_addr s_len s_j : BitVec 32) (ea sa p da : Int)'
BIND = '(s_space s_retval s_space_addr s_len s_j : BitVec 32) (p da : Int)'

# FREE values: (block, slot, block_map's text) -> (binder, type). The target's hypothesis takes the slot at EVERY value.
FREE = {(9, 5, 'or'): ('y', 'BitVec 32'),                     # j := ((p[0] & 63) << 8) | p[1]
        (10, 4, 'conv18'): ('y', 'BitVec 32'),                # len := trunc (p + 2 − src)
        (15, 5, 'add'): ('y', 'BitVec 32'),                   # j := chk addNsw (zext b) 1 (srcR_mopW: every word)
        (18, 3, 'sub'): ('y', 'BitVec 32'),                   # space := chk subNsw space j (srcR_mopW)
        (19, 5, 'dec'): ('y', 'BitVec 32'),                   # j := chk addNsw j (−1) (srcR_mopW)
        (23, 4, 'conv58'): ('y', 'BitVec 32')}                # len := trunc (p + 1 − src)
# WRITTEN values: (block, slot, block_map's text) -> the value's text at the stepper's spelling, implicits included
# (RESULTS-DN-M2-X86-S3P XM4 and "What S3b takes" 2; card stepped-width-exact). The outer loop needs b13's p.
SXV = '@BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n s_j)'
VALUE = {(13, 8, 'add[(0,), add.ptr28_ix]'): '(0 + %s)' % SXV}   # p := 0 + toIntS (sext j)
ADD1 = {'add[x.8, (1,)]': '(p + 1)', 'add[x.9, (1,)]': '(da + 1)'}

# Regions. RD: −2^60 ≤ p ≤ 2^60, 0 ≤ da ≤ Ld. RP: RD with 0 ≤ p, on the copy path b15, b16, b18–b21 only (b20's and b21's
# guard `p + 1 = 0` is DECIDED from it; b14's read of base[p] establishes it; v1.1.2's b17, b18, b20–b23). SRD: none (the
# entry, and the blocks whose only successor is the return). M2 has no `dend` slot (v1.1.1's layout), so RD bounds p and da.
SRD_BLOCKS = {0, 4, 8, 12, 17, 24, 27}
RP_BLOCKS = {15, 16, 18, 19, 20, 21}
FRAME = {k: ('SRD' if k in SRD_BLOCKS else 'RP' if k in RP_BLOCKS else 'RD') for k in range(NBLK)}
INTRO = {'SRD': [], 'RD': ['hp0', 'hpL', 'ha0', 'haL'], 'RP': ['hp0', 'hpL', 'ha0', 'haL']}
PREM = {8: ('hp0', 'hpL'), 9: ('ha0', 'haL')}
FARGS = {'SRD': 'R base dest s_end s_src', 'RD': 'R base dest s_end s_src Ld', 'RP': 'R base dest s_end s_src Ld'}

SXB = {13: 's_j'}                              # the sext bound in context before the run (v1.1.2's b15)
SPLITS = {2: 1, 7: 1, 13: 1}                   # srcR_iteB after the run (`p = end`, `p + 1 = end`, `0 + ix = 0`)
MOPW = {15, 18, 19}                            # srcR_mopW at the stop (the probe's XM5, XM6; v1.1.2's b17, b21)
SEL = {21}                                     # vrunRSNJS (the two selects; v1.1.2's b23)
HAND = {11, 27}                                # hand-written lemmas (b11 decided; the default)
# A DISCLOSED budget at a MEASURED need (card heartbeats-per-decl). b20 and b21 are v1.1.2's b22 and b23 CODE (the weighted
# planner reads both pairs identically, price-863 vs price-839), and v1.1.2's need there was MEASURED (PREDICTIONS-DN-X86-S3B
# ADDENDUM 1: d22R 236,184 → 400,000, d23R 605,341 → 800,000 by S3B-2p's rule). Pinned at those; the arm's profile re-reads them
# (PREDICTIONS-DN-M2-X86-S3B M3B-2p fixes the rule by which a reading changes this table, by dated ADDENDUM).
# ADDENDUM 1 (2026-12-07, after bf-1031): the arm's profile read d20R 217,041 (rule: 400,000, unchanged) and d21R 551,817
# (rule: 551,817 × 1.2 = 662,180.4, up to 700,000: reset from the pinned 800,000); no other reading over 180,000.
BUDGET = {20: 400000, 21: 700000}

DOC = {
    0: '`256 < space` (a constant test, split): block 1 or block 2, with retval 0, space.addr := space, len −1, j 0, '
       'end.addr := end, src.addr := src, p := src, dest.addr 0',
    1: 'space.addr := 256, then block 2',
    2: '`p = end` SPLIT after the run: block 4 or block 3',
    3: 'base[p] read, its poison join, the zero test (split): block 5 or block 4',
    4: 'retval := −1, the return (block 27)',
    5: 'block 6, the outer loop\'s head',
    6: 'the outer loop\'s head (musl\'s `for (;;)`, no counter): base[p] read, its poison join, `b & 192` tested (split): '
       'block 7 (a pointer) or block 14 (a label)',
    7: '`p + 1 = end` SPLIT after the run: block 8 or block 9',
    8: 'retval := −1, the return (block 27)',
    9: 'base[p] and base[p + 1] read, two poison joins, `chk shl … 8` stepped (srcR_mop), j := the pointer\'s offset, '
       '`len < 0` (split): block 10 or block 11, at EVERY j',
    10: 'len := trunc (p + 2 − src), then block 11, at EVERY len',
    12: 'retval := −1, the return (block 27)',
    13: 'p := 0 + toIntS (sext j) (its bound from `sxBP`); the guard `p = 0` SPLIT after the run, base\'s probe at p − 1 in '
        'its else arm: block 26 AT the value written (the outer loop\'s measure reads it; not at every p)',
    14: 'base[p] read, its poison join, the zero test (split): block 15 or block 22',
    15: 'base[p] re-read, its poison join, j := chk addNsw (zext b) 1 by srcR_mopW (every word), `end − p ≤ sext j` (split): '
        'block 17 or block 16, at EVERY j',
    16: '`space < j` (split): block 17 or block 18',
    17: 'retval := −1, the return (block 27)',
    18: 'space := chk subNsw space j by srcR_mopW (every word; M2\'s own step), then block 19, at EVERY space',
    19: 'the copy loop\'s test: j := chk addNsw j (−1) by srcR_mopW (every word), `j ≠ 0` (split): block 20 or block 21, at '
        'EVERY j',
    20: '`*dest++ = *++p`: the guard `p + 1 = 0` decided (0 ≤ p), base\'s probe at p and read at p + 1, the poison join, the '
        'guard `dest.addr + 1 = 0` decided, dest\'s probe at dest.addr, the store: block 19 at p + 1, dest.addr + 1',
    21: 'b20\'s shape with two selects (vrunRSNJS: each splits its continuation, 4 jumps): the label\'s terminator stored: '
        'block 25 at p + 1, dest.addr + 1',
    22: '`len < 0` (split): block 23 or block 24',
    23: 'len := trunc (p + 1 − src), then block 24, at EVERY len',
    24: 'retval := len, the return (block 27)',
    25: 'block 26',
    26: 'block 6, the outer loop\'s back edge',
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
    """The name slot x.m carries in block k's lemma (x.6, x.7 are end and src after block 0)."""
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
    if (k, m, s) in VALUE:
        return VALUE[(k, m, s)], None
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
    table, used, usedv = {}, set(), set()
    for k, lab, body in blocks:
        out = []
        leaves(body, BM.short, {}, out)
        succ = {}
        for atom, _binds in out:
            items = tuple_items(atom)
            if len(items) != 15:
                raise Refuse('block %d: a jump tuple of %d items' % (k, len(items)))
            tgt = BM.short(items[0])
            if not (tgt.startswith('(') and tgt.endswith(',)')):
                raise Refuse('block %d: jump target %s' % (k, tgt))
            tgt = int(tgt[1:-2])
            if BM.short(items[14]) != '(0,)':
                raise Refuse('block %d: trailing slot %s' % (k, BM.short(items[14])))
            vals, frees = {}, []
            for m in range(1, 14):
                s = BM.short(items[m])
                if m in FIXED:
                    if s != 'x.%d' % m:
                        raise Refuse('block %d: fixed slot x.%d changes to %s' % (k, m, s))
                    continue
                v, f = render(k, m, s)
                if f:
                    frees.append(f)
                    used.add((k, m, s))
                if (k, m, s) in VALUE:
                    usedv.add((k, m, s))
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
    if usedv != set(VALUE):
        raise Refuse('VALUE keys not met in T: %s' % sorted(set(VALUE) - usedv))
    check_hand(table)
    return table, (tl, n, sha)


def own_state(k):
    return tuple(slot_name(k, m) for m in STATE_SLOTS)


def check_hand(table):
    """The hand-written lemmas' and loops' assumptions, read from the derived table: b11 jumps to 12 and 13 with its own state
    (d11R); b27 has no jump (the default); and for SrcDnM2L.lean's loops: b6 → 7, 14 and b26 → 6 with their own states, b13 →
    26 with only p changed (to the written value), b20 → 19 and b21 → 25 with only p and dest.addr stepped, b5 → 6 own state."""
    if table[11][1] != {12: (own_state(11), ()), 13: (own_state(11), ())}:
        raise Refuse('block 11: jumps %s' % table[11][1])
    if table[27][1]:
        raise Refuse('block 27: has jumps')
    for k, tgts in ((6, (7, 14)), (26, (6,)), (5, (6,)), (25, (26,))):
        if table[k][1] != {t: (own_state(k), ()) for t in tgts}:
            raise Refuse('block %d: jumps %s' % (k, table[k][1]))
    want13 = list(own_state(13))
    want13[STATE_SLOTS.index(8)] = VALUE[(13, 8, 'add[(0,), add.ptr28_ix]')]
    if table[13][1] != {26: (tuple(want13), ())}:
        raise Refuse('block 13: jumps %s' % table[13][1])
    for k, t in ((20, 19), (21, 25)):
        want = list(own_state(k))
        want[STATE_SLOTS.index(8)] = '(p + 1)'
        want[STATE_SLOTS.index(9)] = '(da + 1)'
        if table[k][1] != {t: (tuple(want), ())}:
            raise Refuse('block %d: jumps %s' % (k, table[k][1]))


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
    for m in (8, 9):
        i = STATE_SLOTS.index(m)
        same_prop = FRAME[k] == FRAME[tgt] if m == 8 else FRAME[k] != 'SRD'
        if same_prop and vals[i] == own[i]:
            out += list(PREM[m])
        else:
            out += ['(by omega)', '(by omega)']
    return out


def discharge(k, tgt, st):
    vals, frees = st
    if tgt == 27:
        return 'jRD (d27R R base dest s_end s_src %s _ (by assumption)) rfl rfl' % ' '.join(['_'] * len(STATE_SLOTS))
    args = ['_'] * len(frees) + prem_args(k, tgt, st) + ['_', '(by assumption)']
    return 'jRD (H%d %s) rfl rfl' % (tgt, ' '.join(args))


HEAD = '''/-
  STATUS-vir row 874 stage S3b (PREDICTIONS-DN-M2-X86-S3B; GENERATED by tools/mk_dn_m2_s3b.py, do not edit): the stage-3 FRAME
  of the agent-written musl fix M2's hardened term (`SRD`: block k's entry is in range on every store with region map R; sDn1's
  13 slots, splitN 54, default 27) and its 28 block lemmas in CPS. Every jump's target and new state was read from T's term by
  the generator (TL_dn_expand_m2_mcvj.lean, %d B, sha256/12=%s). The regions: RD, −2^60 ≤ p ≤ 2^60, 0 ≤ dest.addr ≤ Ld; RP,
  RD with 0 ≤ p (the copy path b15, b16, b18–b21, from b14's read); end.addr and src.addr are `s_end` and `s_src` after block
  0, with 0 ≤ src ≤ end ≤ 65,535 (B1, MsgLen) and Lb, Ld ≤ 2^60 as section hypotheses. Three tests no RSN rule takes are
  SPLIT by srcR_iteB after the run (b2, b7, b13), with b13's sext bound in context at the stepper's spelling (`sxBP`); three
  checked ops on a free word step by srcR_mopW (b15, b18, b19); b21's two selects by vrunRSNJS. M2's one changed compare, b11's
  `p − 0 ≤ sext j`, is DECIDED by cases through `sleY` (d11R), and b13 hands block 26 the value it writes: the outer loop's
  measure needs both (S2B/SrcDnM2L.lean). ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within
  its length.
-/
import Brownfield.GreenDnM2H
import Brownfield.S2B.SrcSel
import Brownfield.S2B.SrcRW

namespace Brownfield.SRCDNM2
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRD (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (k : Nat)
    (s_space s_retval s_space_addr s_len s_j : BitVec 32) (ea sa p da : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app DNV.M2.FatDnM2 (DNV.One.sDn1 k s_space s_retval s_space_addr s_len s_j ea sa p da
    base dest s_end s_src), σ)

/-- The region: −2^60 ≤ p ≤ 2^60, 0 ≤ dest.addr ≤ Ld. -/
def RD (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Ld : Nat) (k : Nat)
    (s_space s_retval s_space_addr s_len s_j : BitVec 32) (ea sa p da : Int) : Prop :=
  -1152921504606846976 ≤ p → p ≤ 1152921504606846976 → 0 ≤ da → da ≤ (Ld : Int) →
    SRD R base dest s_end s_src k s_space s_retval s_space_addr s_len s_j ea sa p da

/-- The copy path's region (b15, b16, b18–b21): RD with 0 ≤ p, from b14's read of base[p]. -/
def RP (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Ld : Nat) (k : Nat)
    (s_space s_retval s_space_addr s_len s_j : BitVec 32) (ea sa p da : Int) : Prop :=
  0 ≤ p → p ≤ 1152921504606846976 → 0 ≤ da → da ≤ (Ld : Int) →
    SRD R base dest s_end s_src k s_space s_retval s_space_addr s_len s_j ea sa p da

theorem goRD {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 DNV.M2.FatDnM2)) = some (.const (.int k)))
    (hb : (splitN 54 dn_expand_m2_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 DNV.M2.FatDnM2, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 DNV.M2.FatDnM2) := by hinr [DNV.One.sDn1])
    (hA : Atom.InR₂ a := by hinr [DNV.One.sDn1]) : SrcInRange (.app DNV.M2.FatDnM2 a, σ) :=
  enterR k DNV.M2.dnM2_chain ha hv hb hI hA h

theorem goRRD {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 DNV.M2.FatDnM2)) = some (.const (.int 27)))
    (h : SrcInRange (((raiseT DNV.dRetDn).subst 0 v).subst 0 DNV.M2.FatDnM2, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 DNV.M2.FatDnM2) := by hinr [DNV.One.sDn1])
    (hA : Atom.InR₂ a := by hinr [DNV.One.sDn1]) : SrcInRange (.app DNV.M2.FatDnM2 a, σ) := by
  rw [← DNV.M2.dnM2_default] at h
  exact enter_defaultR 27 DNV.M2.dnM2_chain ha hv rfl hI hA h

/-- A jump: its in-range fact tried STRUCTURALLY first, pairs split, only a prim reaching `hinr` (SrcUw's `jRU`). -/
theorem jRD {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app DNV.M2.FatDnM2 a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | ((repeat' (first | exact inR_of_noPrim rfl | refine inR_pair ?_ ?_)); all_goals hinr [DNV.One.sDn1])) :
    SrcInRange (.app DNV.M2.FatDnM2 a, σ) :=
  jumpR h ha ha' hA

/-- An i32 slot widened by `sext` to 64 bits keeps its i32 bounds (v1.1.2's probe `sxB`). -/
theorem sxB (x : BitVec 32) : -2147483648 ≤ (x.signExtend 64).toInt ∧ (x.signExtend 64).toInt < 2147483648 := by
  rw [DNV.sxI]
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  omega

/-- sxB at the stage-3 stepper's spelling of `toIntS 64 (sext 32 64 x)`, IMPLICITS INCLUDED (v1.1.2's S2B/SrcDn.lean `sxBP`,
  RESULTS-DN-X86-S3B ADDENDUM 2: the printed form `(BitVec.signExtend WPair.p32_64.hi.n x).toInt` hides both implicits). -/
theorem sxBP (x : BitVec 32) :
    -2147483648 ≤ @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x) ∧
    @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x) < 2147483648 := sxB x

/-- b11's compare at a FREE word j (GreenDnJ3's `sle_sx` takes j as `ofInt 32 a`; stage 3's slot is any word): the probe's
  `sleY` (RESULTS-DN-M2-X86-S3P XM3). -/
theorem sleY (y : BitVec 32) {e : Int} (he1 : -9223372036854775808 ≤ e) (he2 : e < 9223372036854775808) :
    (BitVec.ofInt 64 e).sle (y.signExtend 64) = decide (e ≤ y.toInt) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.sle_iff_toInt_le, DNV.sxI, toInt64 he1 he2]

/-- Block 27 (%s): the default, `ret retval` (prim-free). -/
theorem d27R (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) %s :
    SRD R base dest s_end s_src 27 %s := by
  intro σ hσ
  refine goRRD rfl rfl ?_; unfold DNV.dRetDn
  vrunRSNJ DNV.M2.FatDnM2_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, DNV.M2.FatDnM2_subst])

section
variable (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Lb Ld : Nat)
    (hB : R.lookup base = some Lb) (hD : R.lookup dest = some Ld) (hLb : Lb ≤ 2 ^ 60) (hLd : Ld ≤ 2 ^ 60)
    (hE0 : 0 ≤ s_end) (hE1 : s_end ≤ 65535) (hS0 : 0 ≤ s_src) (hS1 : s_src ≤ s_end)
include hB hD hLb hLd hE0 hE1 hS0 hS1
'''

NUMS = '''  have h60b : Lb ≤ 1152921504606846976 := hLb
  have h60d : Ld ≤ 1152921504606846976 := hLd'''

D11 = '''/-- Block 11 (%s): `ofInt 64 (p − 0) ≤ sext j` (signed), M2's one changed compare, DECIDED by cases through `sleY` at a
  free word j (the probe's E11, XM3): block 12 when p ≤ j.toInt, else block 13 with the fact ¬ p ≤ j.toInt handed on (the
  outer loop's measure needs it on the pointer path). -/
theorem d11R (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p da : Int)
    (H12 : SRD R base dest s_end s_src 12 s_space s_retval s_space_addr s_len s_j s_end s_src p da)
    (H13 : ¬ p ≤ s_j.toInt → RD R base dest s_end s_src Ld 13 s_space s_retval s_space_addr s_len s_j s_end s_src p da) :
    RD R base dest s_end s_src Ld 11 s_space s_retval s_space_addr s_len s_j s_end s_src p da := by
  intro hp0 hpL ha0 haL σ hσ
%s
  refine goRD 11 rfl rfl rfl ?_; vnorm DNV.M2.FatDnM2_subst
  iterate 3 (vstepRSNJ; try vnorm DNV.M2.FatDnM2_subst)
  by_cases hle : p ≤ s_j.toInt
  · refine srcR_ite_true rfl (congrArg some ((sleY s_j (by omega) (by omega)).trans (decide_eq_true (by omega))))
      (inR_of_noPrim rfl) ?_
    (try vnorm DNV.M2.FatDnM2_subst)
    exact jRD (H12 _ (by assumption)) rfl rfl
  · refine srcR_ite_false rfl (congrArg some ((sleY s_j (by omega) (by omega)).trans (decide_eq_false (by omega))))
      (inR_of_noPrim rfl) ?_
    (try vnorm DNV.M2.FatDnM2_subst)
    exact jRD (H13 hle hp0 hpL ha0 haL _ (by assumption)) rfl rfl
'''

ARM_NOTE = '''/-
  THE ARM (red first, PREDICTIONS-DN-M2-X86-S3B; GENERATED by tools/mk_dn_m2_s3b.py --arm, do not edit): the module below with
  b13's sext bound stated at the `signExtend 64` spelling (`sxB`, v1.1.2's probe fact) in place of the stage-3 stepper's WPair
  spelling (`sxBP`), in namespace Brownfield.SRCDNM2A. Nothing else differs (tools/mk_dn_m2_s3b.py emits both from one text).
-/
'''


def block(k, lab, succ):
    fr = FRAME[k]
    hs = [hyp(k, t, succ[t]) for t in sorted(succ) if t != 27]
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
    out.append('  refine goRD %d rfl rfl rfl ?_; %s DNV.M2.FatDnM2_subst' % (k, step))
    for _ in range(SPLITS.get(k, 0)):
        out.append('  all_goals (try (refine Brownfield.SRS.srcR_iteB (by hinr [Atom.InR₂]) ?_ ?_))')
        out.append('  all_goals vrunRSNJ DNV.M2.FatDnM2_subst')
    if k in MOPW:
        out.append('  all_goals (refine Brownfield.SRW.srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_))')
        out.append('  all_goals vrunRSNJ DNV.M2.FatDnM2_subst')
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
    head = HEAD % (n, sha, table[27][0], BIND0, state_text(own_state(0)))
    if profile:
        head = head.replace('import Brownfield.S2B.SrcRW\n',
                            'import Brownfield.S2B.SrcRW\nimport Mathlib.Util.CountHeartbeats\n\nset_option Elab.async false\n', 1)
        if 'set_option Elab.async false' not in head:
            raise Refuse('--profile: the header anchor did not match')
    out = [head]
    for k in range(27):
        lab, succ = table[k]
        if profile:
            out.append('#count_heartbeats in')
        if k in BUDGET:
            out.append('set_option maxHeartbeats %d in' % BUDGET[k])
        if k == 11:
            out.append(D11 % (lab, NUMS))
        else:
            out.extend(block(k, lab, succ))
            out.append('')
    out.append('end')
    out.append('')
    out.append('end Brownfield.SRCDNM2')
    out.append('')
    for nm in ['sxB', 'sxBP', 'sleY', 'goRD', 'goRRD', 'jRD'] + ['d%dR' % k for k in range(NBLK)]:
        out.append('#print axioms Brownfield.SRCDNM2.%s' % nm)
    text = '\n'.join(out) + '\n'
    if arm:
        n_sx = text.count('obtain ⟨hc1, hc2⟩ := sxBP ')
        text = text.replace('obtain ⟨hc1, hc2⟩ := sxBP ', 'obtain ⟨hc1, hc2⟩ := sxB ')
        text = text.replace('Brownfield.SRCDNM2', 'Brownfield.SRCDNM2A')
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
