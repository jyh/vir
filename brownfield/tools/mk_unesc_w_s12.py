#!/usr/bin/env python3
"""mk_unesc_w_s12.py — STATUS-vir row 825, stage S12 (PREDICTIONS-UNESC-W-S12): stages 1 and 2 of the S2B chain for sudo 1.9.5p2's
set_cmnd W twin (the fix of CVE-2021-3156), T's hardened term TL_unesc_w_fixed_mcvj.lean, GENERATED, statements never typed.
Re-aimed from tools/mk_cares_whole_s12.py (row 801), whose SPLIT DESIGN it keeps.

usage: python3 -I tools/mk_unesc_w_s12.py [--outdir DIR]     (default DIR: this tree; files are opened 'x', never overwritten)

THE SPLIT DESIGN, at zero parameters. W's entry has NO parameters (`def unesc_w_fixed_mcvj  : Code :=`, no `ofInt` letOp): it IS
the app into the dispatcher. So the typed term `eTyUw` is the closed core `uwCore = .app uwFix uwState` itself (`uwFix` T's
dispatcher `WV.FatWv` re-annotated by `retypeA`, `uwState` T's initial tuple), every fact about it is decided by the KERNEL
(`decide +kernel`), and there is NO peel: the template's five `rw [peels]` steps are absent, not empty. Every link to the L2 term
is by erasure (`lowerT ∘ retypeT = lowerT`, `lowerT ∘ raiseT = id`) and the stepper's normaliser with `uwFix_subst`.
W differs from the c-ares whole in four READ shapes, each asserted below: (1) zero parameters; (2) a POINTER result, the pair
`prod tbool tint` (so control (b) refuses `bits w64`, TypedUj's form, where the whole's refused the pair); (3) the top theorem's
precondition and instance on ONE line; (4) binder groups with several names (`(z1 z2 : Int)`). The whole's `ctlWj_ok2_big`
has no analogue: W has no parameter, so S2's range test has no premise to fail (DECLARED, not replaced).
Writes, under DIR:
  Brownfield/S2B/TypedUw.lean     stage 1: the typed term (the core), its kernel facts, the derivation, the four controls
  Brownfield/S2B/StaticsUw.lean   stage 2: ok2, the table bound, Good, the closed instance's normal form, the link to WV.eWv'
  Brownfield/S2B/EnvUw.lean       stage 2: S2B's compile theorem with EnvWj's generic `envRel_cap4` (imported, not copied)
  Brownfield/S2B/TransferUw.lean  stage 2: unesc_w_cvj_value (GreenUnescWJV3) onto the TYPED instance, value AND store
  attempts/S12UwReds.lean         TWO reds: uw_value_typed's text with call's region claimed to hold its OLD contents fu, and
                                  uw_link's text with s1 and s2 swapped in WV.eWv''s arguments
READ, never typed:
- Γ₀'s order from the term's CAP-VAR header (four caps, asserted); the entry's parameter list (none, asserted);
- uwState and the closed instance's normal form: tools/splice_entry.py's and splice_entry_cv.py's outputs, each asserted to be
  exactly `.app FatWv (…)`; the closed one asserted byte-equal to eWv'_eq's right-hand side (GreenUnescWJV3);
- the result type from unesc_w_cvj_value's first post value `(.pair (.const (.bool …)) (.const (.int …)))`, cross-checked against
  sWv's retval slots (Int, then the Bool flag) and dRetWv's two `ret`s of a pair (GreenUnescWJ);
- unesc_w_cvj_value's binder groups (verbatim, every name passed in order), its precondition, its instance, its PostWv arguments;
- PostWv's region conjunction (GreenUnescWJ), into which the post's call contents are put for hC;
- the Transfer's opens: each name of the statement that GreenUnescWJV3's opens or Brownfield.WV's defs supply.
Refuses (rc 2) on any shape it does not expect.
DECLARED (the helm's condition): under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not
addresses, so the program is not byte-for-byte sudo's caller."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TL = 'Brownfield/TL_unesc_w_fixed_mcvj.lean'
GJ = 'Brownfield/GreenUnescWJ.lean'
TOP = 'Brownfield/GreenUnescWJV3.lean'
WVFILES = ['Brownfield/UnescWSpec.lean', 'Brownfield/GreenUnescWJ.lean', 'Brownfield/GreenUnescWJV1.lean',
           'Brownfield/GreenUnescWJV2a.lean', 'Brownfield/GreenUnescWJV2b.lean', 'Brownfield/GreenUnescWJV2c.lean', TOP]
NAME = 'unesc_w_fixed_mcvj'
FAT = 'FatWv'
THM = 'unesc_w_cvj_value'
DECL = ('DECLARED: under --in-tag the caller\'s pointer array holds TAGS (0 NULL, j the caller\'s string s_j), not addresses, '
        'so\n  the program is not byte-for-byte sudo\'s caller.')
# names the Transfer's own text binds or uses; a source binder with one of these names would be captured
ADDED = {'σ', 'σf', 'hP', 'hd', 'hwf', 'a', 'w', "σ'", 'hs', 'hw', 'n', 'hI', "a'", "w'", "hs'", "hw'", 'hv', 'hpost', 'v',
         'σq', "hv'", 'hq', 'hσ', 'hQ', 'hvR', 'hR'}


def refuse(msg):
    print('mk_unesc_w_s12: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def rd(p):
    return open(os.path.join(HERE, p), encoding='utf-8').read()


def tok(name):
    return re.compile(r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'])" % re.escape(name))


def once(text, old, new, what):
    if text.count(old) != 1:
        refuse('%s: the anchor occurs %d times' % (what, text.count(old)))
    return text.replace(old, new)


def groups_of(s, what):
    """Top-level parenthesised groups of s; refuses on anything between them but spaces."""
    out, depth, start, last = [], 0, None, 0
    for k, ch in enumerate(s):
        if ch == '(':
            if depth == 0:
                if s[last:k].strip():
                    refuse('%s: text %r between groups' % (what, s[last:k].strip()[:40]))
                start = k
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth < 0:
                refuse('%s: unbalanced' % what)
            if depth == 0:
                out.append(s[start:k + 1])
                last = k + 1
    if depth != 0 or s[last:].strip():
        refuse('%s: unbalanced or trailing text %r' % (what, s[last:].strip()[:40]))
    return out


def binders(s, what):
    """(names, group) for each explicit binder group of s."""
    res = []
    for g in groups_of(s, what):
        m = re.match(r'\(([^:(){}\[\]]+?) : (.+)\)$', g, re.S)
        if not m:
            refuse('%s: a group is not an explicit binder: %r' % (what, g[:60]))
        res.append((m.group(1).split(), g))
    return res


def app_split(entry, what):
    """`.app FatWv (STATE)` whole: return STATE."""
    head = '.app %s ' % FAT
    if not entry.startswith(head) or entry.count(FAT) != 1:
        refuse('%s: not `%s(…)` with one %s (%d)' % (what, head, FAT, entry.count(FAT)))
    st = entry[len(head):]
    if len(groups_of(st, what + ' state')) != 1:
        refuse('%s: the state is not one group' % what)
    return st


def main(argv):
    outdir = HERE
    if argv[1:2] == ['--outdir']:
        outdir = argv[2]
    elif len(argv) > 1:
        refuse('usage: [--outdir DIR]')

    tl = rd(TL)
    hdr = re.search(r'Γ₀ = \[([^\]]*)\] \(index 0 first\)', tl)
    gamma = [g.strip()[4:] for g in hdr.group(1).split(',')] if hdr else refuse('no CAP-VAR header')
    if len(gamma) != 4 or len(set(gamma)) != 4:
        refuse('Γ₀ has %d caps, expected four distinct' % len(gamma))
    if not re.search(r'^def %s  : Code :=\n  \(\.app \(\.code true %s_body\) ' % (NAME, NAME), tl, re.M):
        refuse('the entry is not the parameterless app into the dispatcher')
    if 'ARG_' in tl or '.ofInt' in tl.split('def %s  : Code :=' % NAME)[1]:
        refuse('the entry carries a parameter or an ofInt letOp')
    print('Γ₀ (index 0 first):', gamma, '; parameters: none (the entry IS the app into the dispatcher)')

    top = rd(TOP).split('\n')
    i = [k for k, l in enumerate(top) if l.startswith('theorem %s (' % THM)]
    if len(i) != 1:
        refuse('theorem %s ( found %d times' % (THM, len(i)))
    i = i[0]
    t = [k for k in range(i, i + 20) if top[k].startswith('    Triple (')]
    if len(t) != 1:
        refuse('%s\'s Triple line found %d times' % (THM, len(t)))
    t = t[0]
    btext = ' '.join([top[i][len('theorem %s ' % THM):]] + [l.strip() for l in top[i + 1:t]])
    if not btext.endswith(' :'):
        refuse('%s\'s binders do not end with " :"' % THM)
    bs = binders(btext[:-2], THM + ' binders')
    names = [n for ns, _ in bs for n in ns]
    if len(set(names)) != len(names):
        refuse('repeated binder names %s' % names)
    if ADDED & set(names):
        refuse('source binders %s collide with the Transfer\'s own names' % sorted(ADDED & set(names)))
    args = bs[0][0]
    if bs[0][1] != '(%s : Int)' % ' '.join(args) or sorted(args) != sorted(gamma):
        refuse('%s\'s first group %r is not the four caps' % (THM, bs[0][1]))
    tg = groups_of(top[t].strip()[len('Triple '):], 'Triple line')
    if len(tg) != 2:
        refuse('the Triple line holds %d groups, expected precondition and instance' % len(tg))
    pre, inst = tg
    if inst != "(eWv' %s)" % ' '.join(args):
        refuse('%s\'s instance is %r' % (THM, inst))
    e = [k for k in range(t + 1, t + 5) if top[k].endswith(' := by')]
    if not e:
        refuse('%s\'s statement end not found' % THM)
    post = ' '.join(l.strip() for l in top[t + 1:e[0] + 1])[:-len(' := by')]
    pg = groups_of(post, 'post')
    if len(pg) != 1 or not pg[0].startswith('(PostWv '):
        refuse('the post is not one PostWv application')
    pargs = groups_of_or_tokens(pg[0][len('(PostWv '):-1])
    print('%s: line %d; %d binder groups, %d names %s' % (THM, i + 1, len(bs), len(names), names))
    print('precondition %s; instance %s' % (pre, inst))

    gj = rd(GJ)
    pd = re.search(r'^def PostWv (.*) : Atom₂ → Assn :=\n  fun v σ => v = v0 ∧ (\(.*\)) σ$', gj, re.M)
    if not pd:
        refuse('PostWv\'s definition not in the expected shape')
    pparams = [n for ns, _ in binders(pd.group(1), 'PostWv params') for n in ns]
    if len(pparams) != 13 or pparams[11:] != ['v0', 'hC'] or len(pargs) != 13 or pargs[:11] != pparams[:11]:
        refuse('PostWv\'s arguments %s do not line up with its parameters %s' % (pargs, pparams))
    v0, hcv = pargs[11], pargs[12]
    regions = pd.group(2)
    if len(tok('hC').findall(regions)) != 1:
        refuse('PostWv: hC occurs %d times' % len(tok('hC').findall(regions)))
    regions = tok('hC').sub(lambda _m: hcv, regions)
    print('result %s; call after %s' % (v0, hcv))
    print('the final store\'s regions (PostWv\'s, filled):', regions)

    if not re.fullmatch(r'\(\.pair \(\.const \(\.bool (?:true|false)\)\) \(\.const \(\.int -?\d+\)\)\)', v0):
        refuse('the result %r is not a (bool, int) pair' % v0)
    sw = re.search(r'^def sWv (.*) : Atom₂ :=$', gj, re.M)
    if not sw or '(s_retval : Int)' not in sw.group(1) or '(s_retval_nul : Bool)' not in sw.group(1):
        refuse('sWv\'s retval slots are not Int and its Bool flag')
    dr = re.search(r'^def dRetWv : Code := (.*)$', gj, re.M)
    if not dr or dr.group(1).count('(.ret (.pair (.const (.bool ') != 2 or dr.group(1).count('(.ret ') != 2:
        refuse('dRetWv does not return a (bool, ·) pair on both arms')
    tr = '.prod tbool tint'
    print('result type %s (the first post value; sWv\'s retval Int + Bool flag; dRetWv\'s two pair rets)' % tr)

    def run(cmd):
        p = subprocess.run([sys.executable, '-I'] + cmd, capture_output=True, text=True, cwd=HERE)
        if p.returncode != 0:
            sys.stderr.write(p.stderr)
            refuse('%s rc %d' % (cmd[0], p.returncode))
        out = p.stdout.rstrip('\n')
        if '\n' in out or not out:
            refuse('%s: %d stdout lines' % (cmd[0], len(out.splitlines())))
        return out

    opened = run(['tools/splice_entry.py', TL, NAME, FAT])
    closed = run(['tools/splice_entry_cv.py', TL, NAME, FAT, '--'] + ['%s=%s' % (c, c) for c in gamma])
    state_o = app_split(opened, 'open entry')
    state_c = app_split(closed, 'closed entry')
    q = [k for k, l in enumerate(top) if l.startswith("theorem eWv'_eq (%s : Int) : eWv' %s =" % (' '.join(args), ' '.join(args)))]
    if len(q) != 1 or top[q[0] + 1].strip() != closed + ' := rfl':
        refuse('the closed splice is not eWv\'_eq\'s right-hand side (%d statement lines)' % len(q))
    inst_text = '.app uwFix ' + state_c
    print('uwState %d characters (open), the closed instance %d (byte-equal to eWv\'_eq\'s right-hand side)'
          % (len(state_o), len(state_c)))

    # the Transfer's opens: names of its statement supplied by TOP's opens or by Brownfield.WV's defs
    stmt = ' '.join([btext, pre, regions, v0])
    used = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", stmt))
    opens = []
    for l in top:
        om = re.match(r'^open (Brownfield\.\w+) \(([^)]*)\)$', l)
        if om:
            got = [n for n in om.group(2).split() if n in used]
            if got:
                opens.append('open %s (%s)' % (om.group(1), ' '.join(got)))
    wvdefs = []
    for f in WVFILES:
        wvdefs += re.findall(r'^def (\w+)', rd(f), re.M)
    got = sorted(set(wvdefs) & used)
    if got:
        opens.append('open Brownfield.WV (%s)' % ' '.join(got))
    print('the Transfer\'s opens:', opens)

    ng = len(gamma)
    d = {
        'prov': 'STATUS-vir row 825 stage S12 (PREDICTIONS-UNESC-W-S12; GENERATED by tools/mk_unesc_w_s12.py, do not edit)',
        'decl': DECL,
        'A': ' '.join(args),
        'capsL': '[%s]' % ', '.join('.const (.cap %s)' % c for c in gamma),
        'hdr_c': ', '.join('CAP_' + c for c in gamma),
        'tcaps': '[%s]' % ', '.join(['tcap'] * ng),
        'tr': tr, 'ng': ng,
        'mask4': '[%s]' % ', '.join(['true'] * ng), 'maskF': '[%s]' % ', '.join(['false'] * ng),
        'state_o': state_o, 'inst_text': inst_text,
        'good_cases': ' | '.join(['rfl'] * ng),
        'lens': ' '.join('L' + c for c in gamma),
        'lookups': ' '.join('(h%s : σ.R.lookup %s = some L%s)' % (c, c, c) for c in gamma),
        'run_args': ', '.join('scaleLay %s, BitVec.ofNat 64 L%s' % (c, c) for c in gamma),
        'env_h': ' '.join('h' + c for c in gamma),
        'binders': '\n    '.join(g for _, g in bs), 'pre': pre, 'v0': v0, 'regions': regions, 'names': ' '.join(names),
        'opens': '\n'.join(opens),
    }

    typed = '''/-
  %(prov)s: stage 1 for
  sudo 1.9.5p2's set_cmnd W twin (TL_unesc_w_fixed_mcvj.lean), by the c-ares whole's SPLIT DESIGN at zero parameters: W's entry
  has no parameters, so the typed term `eTyUw` IS the closed core `uwCore = .app uwFix uwState`: `uwFix` is T's dispatcher
  re-annotated by `retypeA` (TypedAvj's annotation, unchanged), `uwState` T's initial tuple. Every fact about the core is decided by
  the KERNEL (`decide +kernel`); there is no peel; the typed lift's erasure is T's term by the erasure lemmas (`lift_tyUw`). FOUR
  caps (Γ₀ = [%(hdr_c)s]), a POINTER result `%(tr)s`. TypedS's store-capable checker, reused unchanged.
  %(decl)s
-/
import Brownfield.S2B.TypedS
import Brownfield.S2B.LowerRetype
import Brownfield.GreenUnescWJ

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT retypeA)
open Brownfield.S2BL

/-- Γ₀ (T's `--cap-var` header): `[%(hdr_c)s]`, four caps. -/
def Γuw : Ctx S₂ := %(tcaps)s

/-- T's initial tuple (tools/splice_entry.py's output, never typed): the atom the fix is applied to, under Γ₀. -/
def uwState : Atom₂ := %(state_o)s

/-- The fix's argument type: `inferA` of that tuple under Γ₀. Its result type is the pointer pair: the default block returns
  `(false, 0)` on retval's NULL flag and `(true, retval)` otherwise. -/
def uwTa : Ty₂ := (inferA Γuw uwState).getD tunit
def uwTr : Ty₂ := %(tr)s

/-- T's dispatcher re-annotated (the fix's argument and result types, each binder by `retypeA`). Closed. -/
def uwFix : Atom₂ := retypeA (uwTa, uwTr) Γuw WV.FatWv

/-- The closed core: the app into the typed dispatcher. -/
def uwCore : Tm₂ := .app uwFix uwState

/-- The typed lift. W's entry has no parameters, so it is the core itself (the template's letOp layer is empty). -/
def eTyUw : Tm₂ := uwCore

theorem FatWv_lower : lowerA WV.FatWv = .code true unesc_w_fixed_mcvj_body := by
  unfold WV.FatWv WV.DlWv; simp only [lowerA, lowerT_raiseT]

theorem uwFix_lower : lowerA uwFix = lowerA WV.FatWv := by
  unfold uwFix; exact lowerA_retypeA _ _ _

/-- The typed lift still lands on T's term: its erasure is T's entry, by the erasure lemmas (no evaluation of the body). -/
theorem lift_tyUw : lowerT eTyUw = unesc_w_fixed_mcvj := by
  unfold eTyUw uwCore uwState unesc_w_fixed_mcvj
  simp only [lowerT, lowerL, lowerA, uwFix_lower, FatWv_lower]

set_option maxRecDepth 200000 in
/-- The core's derivation, decided by the kernel. -/
theorem uwCore_check : checkT Γuw %(mask4)s uwCore uwTr = true := by decide +kernel

/-- The checker accepts the typed lift. -/
theorem uw_check : checkT Γuw %(mask4)s eTyUw uwTr = true := by
  unfold eTyUw
  exact uwCore_check

/-- The derivation. -/
theorem uw_typedB : HasTypeB Γuw %(mask4)s eTyUw uwTr :=
  checkT_sound _ _ _ _ uw_check

set_option maxRecDepth 200000 in
/-- Control (a): the `tunit`-annotated lift (`raiseT` of T's entry) fails the checker. -/
theorem ctlUw_untyped : checkT Γuw %(mask4)s (raiseT unesc_w_fixed_mcvj) uwTr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (b): the result type is constrained: a `bits w64` result is refused (TypedUj's form; the pair is W's own type). -/
theorem ctlUw_bits : checkT Γuw %(mask4)s eTyUw (.base (.bits .w64)) = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- Control (c): crc32's checker, which refuses every store, REFUSES this term, so the store clause is load-bearing here. -/
theorem ctlUw_nostore : S2BT.checkT Γuw %(mask4)s eTyUw uwTr = false := by decide +kernel

set_option maxRecDepth 200000 in
/-- TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem ownUw_untracked : checkT Γuw %(maskF)s eTyUw uwTr = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem uwCore_wfB : Tm.wfB %(ng)d uwCore = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem uwCore_fnOk : Tm.fnOk uwCore = true := by decide +kernel

/-- C2's statics on the typed term. -/
theorem uw_wfB : Tm.wfB %(ng)d eTyUw = true := by
  unfold eTyUw
  exact uwCore_wfB

theorem uw_fnOk : Tm.fnOk eTyUw = true := by
  unfold eTyUw
  exact uwCore_fnOk

end Brownfield.S2BS

#print axioms Brownfield.S2BS.lift_tyUw
#print axioms Brownfield.S2BS.uwCore_check
#print axioms Brownfield.S2BS.uw_typedB
#print axioms Brownfield.S2BS.ctlUw_untyped
#print axioms Brownfield.S2BS.ctlUw_bits
#print axioms Brownfield.S2BS.ctlUw_nostore
#print axioms Brownfield.S2BS.ownUw_untracked
#print axioms Brownfield.S2BS.uw_wfB
#print axioms Brownfield.S2BS.uw_fnOk
''' % d

    statics = '''/-
  %(prov)s: stage 2's
  static premises of S2B's `compile_refines_noovf` for the W twin's typed term `eTyUw` (TypedUw), and its link to the term the L2
  proofs are about (`WV.eWv'`, GreenUnescWJV3). The split design: the core's facts by the kernel, the closed instance in normal
  form by the stepper's normaliser with `uwFix_subst`, the link by erasure. No parameter, so no range premise.
  %(decl)s
-/
import Brownfield.S2B.TypedUw
import Brownfield.S2B.ComposeT
import Brownfield.GreenUnescWJV3
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
open Brownfield.S2BL

set_option maxRecDepth 200000 in
theorem uwCore_ok2 : Tm.ok2 uwCore = true := by decide +kernel

/-- S2's constant-range test (no parameter: the core's fact). -/
theorem uw_ok2 : Tm.ok2 eTyUw = true := by
  unfold eTyUw
  exact uwCore_ok2

set_option maxRecDepth 200000 in
theorem uwCore_hT : (lower2T Γuw uwCore []).2.length < 2 ^ 64 := by decide +kernel

/-- The table is in bound. -/
theorem uw_hT : (lower2T Γuw eTyUw []).2.length < 2 ^ 64 := by
  unfold eTyUw
  exact uwCore_hT

/-- The four caps are good values, one per Γ₀ slot, in Γ₀'s order. -/
theorem uw_good (%(A)s : Int) : Good %(capsL)s := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with %(good_cases)s <;> exact ⟨rfl, rfl, rfl⟩

theorem uw_hlen (%(A)s : Int) : (%(capsL)s : List Atom₂).length = Γuw.length := rfl

set_option maxRecDepth 200000 in
theorem uwFix_wfB0 : Atom.wfB 0 uwFix = true := by decide +kernel

theorem uwFix_subst (k : Nat) (v : Atom₂) : Atom.subst uwFix k v = uwFix :=
  Atom.subst_wfB uwFix v (n := 0) uwFix_wfB0 (Nat.zero_le k)

/-- The closed instance S2B compiles, in normal form (the right-hand side is tools/splice_entry_cv.py's output with the typed
  dispatcher, spliced by tools/mk_unesc_w_s12.py, never typed). -/
theorem uw_inst_eq (%(A)s : Int) : instL 0 %(capsL)s eTyUw =
    %(inst_text)s := by
  simp only [instL]; unfold eTyUw uwCore uwState; vnorm uwFix_subst

theorem uwFix_round : raiseA (lowerA uwFix) = WV.FatWv := by
  rw [uwFix_lower, FatWv_lower]; rfl

/-- S2B's source instance and the L2 proofs' `eWv'` differ only in annotations (erasure; no evaluation of the body). -/
theorem uw_link (%(A)s : Int) :
    raiseT (lowerT (instL 0 %(capsL)s eTyUw)) = WV.eWv' %(A)s := by
  rw [uw_inst_eq, WV.eWv'_eq]
  simp only [lowerT, lowerL, lowerA, raiseT, raiseL, raiseA, uwFix_round]

end Brownfield.S2BS

#print axioms Brownfield.S2BS.uw_ok2
#print axioms Brownfield.S2BS.uw_hT
#print axioms Brownfield.S2BS.uw_good
#print axioms Brownfield.S2BS.uw_hlen
#print axioms Brownfield.S2BS.uw_inst_eq
#print axioms Brownfield.S2BS.uw_link
''' % d

    env = '''/-
  %(prov)s: three of S2B
  `compile_refines_noovf`'s four semantic premises for the W twin's typed instance, as EnvWj. `EnvRel` is FOUR `VRel.cap`s, by
  EnvWj's generic `envRel_cap4` (names no program; imported, not copied), in Γ₀'s order; `Layout` and `MemRel` are the ported
  loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
  %(decl)s
-/
import Brownfield.S2B.EnvWj
import Brownfield.S2B.StaticsUw

namespace Brownfield.S2BE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.LoaderB

/-- **uw_compile_noovf.** the W twin's S2B instance, compiled by S1∘S2 against the scaled loader's layout and memory: every
    returning ⟶₂ run of the typed instance is matched by a word run that ends `done`, with a `VRel`-related result at
    `%(tr)s`. The type and static premises are stages 1–2's; `EnvRel` is `envRel_cap4` (Γ₀'s order); `Layout`/`MemRel` are
    `loader_ok`'s. Open: `hsrc`. -/
theorem uw_compile_noovf (%(A)s : Int) (%(lens)s : Nat) (σ : Store)
    (hw : σ.WF) (hpl : Placed σ) (hcl : CellsInR σ) %(lookups)s
    (hsrc : SrcInRange (instL 0 %(capsL)s eTyUw, σ)) :
    ∀ a σ' w, Steps₂ (instL 0 %(capsL)s eTyUw, σ) (.ret a, σ') → Atom.eval a = some w →
      ∃ n ws m', WN (lower2T Γuw eTyUw []).2 n
          (.run (lower2T Γuw eTyUw []).1 [%(run_args)s] [], scaleMem σ) (.done ws, m') ∧
        VIRC.B.VRel (lower2T Γuw eTyUw []).2 scaleLay σ' uwTr (valOf w) ws := by
  obtain ⟨hL, hM⟩ := loader_ok hw hpl hcl
  exact VIRC.B.compile_refines_noovf Γuw %(mask4)s eTyUw uwTr %(capsL)s _
    uw_typedB uw_wfB uw_fnOk uw_ok2 (uw_hlen %(A)s) (uw_good %(A)s)
    uw_hT (envRel_cap4 %(env_h)s) hL hM hsrc

end Brownfield.S2BE

#print axioms Brownfield.S2BE.uw_compile_noovf
''' % d

    transfer_thm = '''/-- Every ⟶₂ run of S2B's typed instance that returns, returns `(true, 0)` (user_args, not NULL), and leaves the four
  regions as unesc_w_cvj_value's post states them (NewArgv, s1, s2 unchanged; call the unescaped arguments joined by spaces,
  NUL-ended). unesc_w_cvj_value's binders, verbatim. Partial correctness only. -/
theorem uw_value_typed %(binders)s
    (σ σf : Store) (hP : %(pre)s σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 %(capsL)s eTyUw, σ ⊎ σf) (.ret a, σ'))
    (hw : Atom.eval a = some w) :
    valOf w = valOf (%(v0)s : Atom₂) ∧
      ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧
        %(regions)s σq := by
  obtain ⟨n, hI⟩ := (s1_refines _ (uw_frag_typed %(A)s) (σ ⊎ σf)).2.1 a σ' w hs hw
  rw [uw_lowerT_link] at hI
  obtain ⟨a', w', hs', hw', hv⟩ := s1_converse _ (uw_frag_eWv' %(A)s) (σ ⊎ σf) hI
  obtain ⟨-, hpost⟩ := WV.unesc_w_cvj_value %(names)s σ σf hP hd hwf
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
  W twin's L2 value from its closed program (`WV.unesc_w_cvj_value` over `eWv'`, GreenUnescWJV3) carried onto the TYPED instance
  that S2B's chain compiles, through S1, in TransferWj's form, the STORE included: a ⟶₂ `ret` of the typed instance is an IR
  `done` of its `lowerT` (`s1_refines`), which is `eWv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eWv'` (`s1_converse`).
  No ⟶₂ lemma is new. Partial correctness only. The link and the two fragment facts by the split design.
  %(decl)s
-/
import Brownfield.S2B.StaticsUw
import VIRC.S1
import VIRC.Converse

namespace Brownfield.S2BS
open VIRC VIRL1 VIRL2
%(opens)s

set_option maxRecDepth 200000 in
theorem uwFix_fnOk : Atom.fnOk uwFix = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatWv_wfB0 : Atom.wfB 0 WV.FatWv = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem FatWv_fnOk : Atom.fnOk WV.FatWv = true := by decide +kernel

/-- The typed instance and `eWv'` have one IR program (erasure; no evaluation of the body). -/
theorem uw_lowerT_link (%(A)s : Int) :
    lowerT (instL 0 %(capsL)s eTyUw) = lowerT (WV.eWv' %(A)s) := by
  rw [uw_inst_eq, WV.eWv'_eq]
  simp only [lowerT, lowerL, lowerA, uwFix_lower]

theorem uw_frag_typed (%(A)s : Int) : Fragment.ok (instL 0 %(capsL)s eTyUw) = true := by
  rw [uw_inst_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, uwFix_wfB0, uwFix_fnOk]
  rfl

theorem uw_frag_eWv' (%(A)s : Int) : Fragment.ok (WV.eWv' %(A)s) = true := by
  rw [WV.eWv'_eq]
  simp only [Fragment.ok, Tm.wfB, Tm.fnOk, Atom.wfLB, Atom.fnOkL, Nat.reduceAdd, FatWv_wfB0, FatWv_fnOk]
  rfl

%(transfer_thm)s
end Brownfield.S2BS

#print axioms Brownfield.S2BS.uw_lowerT_link
#print axioms Brownfield.S2BS.uw_frag_typed
#print axioms Brownfield.S2BS.uw_frag_eWv'
#print axioms Brownfield.S2BS.uw_value_typed
''' % d

    # the two reds, each one asserted edit of a green theorem's text
    if regions.count(hcv) != 1:
        refuse('red 1: call\'s contents occur %d times in the regions' % regions.count(hcv))
    if 'RegionAt call Lc fu ' not in pre:
        refuse('red 1: the precondition does not hold call at fu')
    red1 = once(transfer_thm, regions, regions.replace(hcv, 'fu'), 'red 1 regions')
    red1 = once(red1, 'theorem uw_value_typed ', 'theorem uw_value_typed_oldC ', 'red 1 name')
    a0 = statics.index('/-- S2B\'s source instance and the L2 proofs\' `eWv\'`')
    a1 = statics.index('\nend Brownfield.S2BS')
    link = statics[a0:a1]
    swapped = ' '.join({'s1': 's2', 's2': 's1'}.get(x, x) for x in args)
    if swapped == ' '.join(args):
        refuse('red 2: s1 and s2 are not both arguments')
    red2 = once(link, "= WV.eWv' %s := by" % ' '.join(args), "= WV.eWv' %s := by" % swapped, 'red 2 instance')
    red2 = once(red2, 'theorem uw_link ', 'theorem uw_link_swap12 ', 'red 2 name')
    red = '''/-
  STATUS-vir row 825 stage S12 (PREDICTIONS-UNESC-W-S12): the TWO REDS, GENERATED by tools/mk_unesc_w_s12.py, each a green
  theorem's text whole with ONE change. (1) uw_value_typed_oldC: call's region claimed to hold its OLD contents fu, where the
  program writes the joined arguments; expected ONE error, on its last `exact`. (2) uw_link_swap12: the link to WV.eWv' with s1
  and s2 swapped in eWv''s arguments; expected ONE error, inside the theorem (the normaliser leaves the two cap slots unequal).
  %(decl)s
-/
import Brownfield.S2B.TransferUw

namespace Brownfield.S2BS.RT
open VIRC VIRL1 VIRL2
open Brownfield.S2BL
%(opens)s

''' % d + red1 + '\n' + red2 + '\nend Brownfield.S2BS.RT\n'

    outs = [('Brownfield/S2B/TypedUw.lean', typed), ('Brownfield/S2B/StaticsUw.lean', statics),
            ('Brownfield/S2B/EnvUw.lean', env), ('Brownfield/S2B/TransferUw.lean', transfer),
            ('attempts/S12UwReds.lean', red)]
    for rel, text in outs:
        if '%(' in text:
            refuse('%s: a placeholder survives' % rel)
        # every #print axioms names a declaration of THIS file (a rename that missed a qualified name prints another's)
        declared = set(re.findall(r"^theorem ([^\s(:]+)", text, re.M))
        printed = re.findall(r"^#print axioms Brownfield\.S2B[SE]\.([^\s]+)$", text, re.M)
        if len(printed) != text.count('#print axioms') or not set(printed) <= declared:
            refuse('%s: #print axioms names %s, not declared here' % (rel, sorted(set(printed) - declared)))
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        open(p, 'x', encoding='utf-8').write(text)
        lines = text.split('\n')
        marks = [(k + 1, l.strip()[:28]) for k, l in enumerate(lines)
                 if l.startswith('theorem uw_value_typed_oldC') or l.startswith('theorem uw_link_swap12')
                 or l.strip().startswith('exact ⟨hv.symm') or l.strip().startswith('raiseT (lowerT')
                 or l.startswith('end Brownfield.S2BS.RT')]
        print('%s: %d lines%s' % (rel, text.count('\n'), ('; marks %s' % marks) if rel.startswith('attempts') else ''))
    return 0


def groups_of_or_tokens(s):
    """Arguments of an application: top-level groups and bare tokens, in order."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == ' ' and depth == 0:
            if cur:
                out.append(cur)
            cur = ''
            continue
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
            if depth < 0:
                refuse('an application\'s arguments are unbalanced')
        cur += ch
    if depth != 0:
        refuse('an application\'s arguments are unbalanced')
    if cur:
        out.append(cur)
    return out


if __name__ == '__main__':
    sys.exit(main(sys.argv))
