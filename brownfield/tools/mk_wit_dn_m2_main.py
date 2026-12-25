#!/usr/bin/env python3
"""mk_wit_dn_m2_main.py — STATUS-vir row 877, PRICE-MUSL-M2-X86 step main (the walk): the agent-written musl fix M2's two x86
statements at X86WitDnM2's instance (D4's contents) taken to their MAIN side (no resource-exit branch). v1.1.2's
tools/mk_wit_dn_main.py (row 858) re-aimed at M2 by an exact ordered rename (30 rules: the files X86DnM2, X86OutDnM2,
X86WitDnM2, X86WitDnM2Run, X86WitDnM2Main, WalkDnM2Count; the namespaces S2BDnM2, WDnM2C, WDnM2K; dnM2_x86j_; the local names
s0DnM2, okDnM2, NDnM2) and prose edits; step M's counts are M2's own (tools/mk_dn_m2_runs_probe.py, logs/bf-1047.log). Its
lineage: W's X86WitUwMain form (row 831, tools/mk_wit_uw_main.py); no byte of the instance and no fuel is typed.

usage: python3 -I tools/mk_wit_dn_m2_main.py --probe              writes attempts/WalkDnM2Count.lean (declared probe, interpreter)
       python3 -I tools/mk_wit_dn_m2_main.py --main PROBE_LOG      writes Brownfield/S2B/X86WitDnM2Main.lean and
                                                                   attempts/X86WitDnM2MainRed.lean (the red: fuel N -> 1)
Every output is opened 'x' (an existing path is refused). Run from any cwd.

DERIVED, each from a file's bytes (the generator refuses, rc 2, when a capture does not match exactly once):
- the start state: the `(.run …)` term of the resource-exit disjunct of X86DnM2.lean's `dnM2_x86j_value` (asserted the same text in
  X86OutDnM2.lean's `dnM2_x86j_out`), its binders replaced by D4's arguments, which are read from X86WitDnM2.lean's
  `dnM2_x86j_value_d4` application by position against the theorem's explicit binders (bracket-aware); the same for the table;
- the layout: the application's `(Ly := …)`; the closed statements: X86WitDnM2Run.lean's `def …_closed_d4` lines;
- the fuel N: M2's word count Wc (step M, logs/bf-1047.log, the one `(n, true, true)` line) scaled by W's walk ratio
  (X86WitUwMain's fuel over W's step-M word count, logs/bf-925.log), rounded UP to a multiple of 50. CONTROL: the same rule on
  the source runs (bf-1047's and bf-925's `(n, true, [...])` lines, X86WitUwRun's NUw) must reproduce X86WitDnM2Run's NDnM2.
- --main reads PROBE_LOG and refuses unless it carries `saltbuild EXIT=0`, the count line `(Wc, true, true)` and the walk line
  `(false, true, true)` (okRun at Wc, Wc + 1 and N).
"""
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OPEN_BR = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}


class Refused(Exception):
    pass


def read(rel):
    return open(os.path.join(HERE, rel), encoding='utf-8').read()


def one(pattern, text, what, flags=0):
    m = re.findall(pattern, text, flags)
    if len(m) != 1:
        raise Refused('%s: %d matches' % (what, len(m)))
    return m[0]


def group_end(text, i):
    """Index one past the bracket group opening at text[i]."""
    stack = []
    for j in range(i, len(text)):
        c = text[j]
        if c in OPEN_BR:
            stack.append(OPEN_BR[c])
        elif stack and c == stack[-1]:
            stack.pop()
            if not stack:
                return j + 1
    raise Refused('unbalanced group at %d' % i)


def top_level_args(text):
    """Split an application's argument text at top-level whitespace."""
    args, i = [], 0
    while i < len(text):
        if text[i].isspace():
            i += 1
        elif text[i] in OPEN_BR:
            j = group_end(text, i)
            args.append(text[i:j])
            i = j
        else:
            j = i
            while j < len(text) and not text[j].isspace() and text[j] not in OPEN_BR:
                j += 1
            args.append(text[i:j])
            i = j
    return args


def explicit_binders(header):
    """Names of the explicit binders `( … : … )` in a theorem header, in order (implicit `{…}` skipped)."""
    names, i = [], 0
    while i < len(header):
        c = header[i]
        if c in OPEN_BR:
            j = group_end(header, i)
            if c == '(':
                inner = header[i + 1:j - 1]
                depth, k = 0, 0
                while k < len(inner):
                    if inner[k] in OPEN_BR:
                        k = group_end(inner, k)
                        continue
                    if inner.startswith(' : ', k):
                        break
                    k += 1
                names.extend(inner[:k].split())
            i = j
        else:
            i += 1
    return names


def subst(text, mp):
    toks = re.findall(r'\w+|\s+|.', text)
    return ''.join(mp.get(t, t) for t in toks)


def derive():
    d = {}
    x1 = read('Brownfield/S2B/X86DnM2.lean')
    x2 = read('Brownfield/S2B/X86OutDnM2.lean')
    wit = read('Brownfield/S2B/X86WitDnM2.lean')
    run = read('Brownfield/S2B/X86WitDnM2Run.lean')
    # the start state and the table, from X1's resource-exit disjunct; X2's must be the same text
    terms = []
    for t in (x1, x2):
        i = t.index('(∃ j Wr, WN ')
        k = t.index('(.run ', i)
        tbl = t[i + len('(∃ j Wr, WN '):k].strip()
        if not tbl.endswith(' j'):
            raise Refused('table capture: %r' % tbl[-20:])
        terms.append((' '.join(tbl[:-2].split()), ' '.join(t[k:group_end(t, k)].split())))
        if t.count('(∃ j Wr, WN ') != 1:
            raise Refused('more than one resource-exit disjunct')
    if terms[0] != terms[1]:
        raise Refused('X1 and X2 differ in the start state or table')
    tbl, st = terms[0]
    # the explicit binders of dnM2_x86j_value up to its colon, and D4's application
    h0 = x1.index('theorem dnM2_x86j_value ')
    h1 = x1.index(' :\n    ∀ a σ\' w', h0)
    binders = explicit_binders(x1[h0 + len('theorem dnM2_x86j_value '):h1])
    a0 = wit.index('def dnM2_x86j_value_d4 :=\n')
    a1 = wit.index('\n\n', a0)
    app = wit[a0 + len('def dnM2_x86j_value_d4 :=\n'):a1].split(None, 1)
    if app[0] != 'dnM2_x86j_value':
        raise Refused('D4 application head: %r' % app[0])
    args = top_level_args(app[1])
    named = [a for a in args if re.match(r'^\(\w+ := ', a)]
    pos = [a for a in args if not re.match(r'^\(\w+ := ', a)]
    mp = dict(zip(binders, pos))
    need = set(re.findall(r'\w+', st + ' ' + tbl)) & set(binders)
    for b in sorted(need):
        if b not in mp:
            raise Refused('binder %s has no argument' % b)
    for b in need:
        if not re.match(r'^[\w.]+$', mp[b]):
            raise Refused('argument for %s is not a plain token: %r' % (b, mp[b]))
    d['s0'] = subst(st, mp)
    d['tbl'] = subst(tbl, mp)
    d['map'] = ', '.join('%s := %s' % (b, mp[b]) for b in sorted(need))
    ly = [re.match(r'^\(Ly := (\w+)\)$', a) for a in named]
    ly = [m.group(1) for m in ly if m]
    if len(ly) != 1:
        raise Refused('Ly: %d' % len(ly))
    d['ly'] = ly[0]
    # X2's application at D4 must carry the same arguments
    b0 = wit.index('def dnM2_x86j_out_d4 :=\n')
    b1 = wit.index('\n\n', b0)
    app2 = wit[b0 + len('def dnM2_x86j_out_d4 :=\n'):b1].split(None, 1)
    if app2[0] != 'dnM2_x86j_out' or top_level_args(app2[1]) != args:
        raise Refused('X2 at D4 is not applied to the same arguments')
    # the closed statements and the run module's namespace and first open line
    d['closed'] = re.findall(r'^def (\w+)_closed_d4 := (\w+)_d4 ', run, re.M)
    if [c for c, s in d['closed']] != [s for c, s in d['closed']] or len(d['closed']) != 2:
        raise Refused('closed statements: %r' % d['closed'])
    d['closed'] = [c for c, _ in d['closed']]
    d['runns'] = one(r'^namespace (\S+)$', run, 'run namespace', re.M)
    d['open1'] = one(r'^(open VIRC .*)$', run, 'run open line', re.M)
    # the fuels
    lm = read('logs/bf-1047.log')
    lw = read('logs/bf-925.log')
    wc = int(one(r'^\((\d+), true, true\)$', lm, 'M2 word count (bf-1047)', re.M))
    ww = int(one(r'^\((\d+), true, true\)$', lw, 'W word count (bf-925)', re.M))
    sc = int(one(r'^\((\d+), true, \[', lm, 'M2 source count (bf-1047)', re.M))
    sw = int(one(r'^\((\d+), true, \[', lw, 'W source count (bf-925)', re.M))
    fw = int(one(r'\[\]\)\.2 (\d+) s0Uw = true := by decide \+kernel', read('Brownfield/S2B/X86WitUwMain.lean'), 'W walk fuel'))
    nuw = int(one(r'^def NUw : Nat := (\d+)$', read('Brownfield/S2B/X86WitUwRun.lean'), 'NUw', re.M))
    ndn = int(one(r'^def NDnM2 : Nat := (\d+)$', run, 'NDnM2', re.M))

    def rule(c, num, den):
        return math.ceil(c * num / den / 50) * 50

    if rule(sc, nuw, sw) != ndn:
        raise Refused('CONTROL: the rule gives %d from %d, NDnM2 is %d' % (rule(sc, nuw, sw), sc, ndn))
    d['wc'], d['N'] = wc, rule(wc, fw, ww)
    d['why'] = 'Wc %d x %d / %d = %.1f, up to %d (control: %d x %d / %d up to %d = NDnM2)' % (
        wc, fw, ww, wc * fw / ww, d['N'], sc, nuw, sw, ndn)
    return d


COUNTW = '''/-- Word-machine steps until no step (tail-recursive): the count, whether it stopped within the fuel, and at `done`. -/
def countW (tbl : Table) : Nat → WSt × WMem → Nat → Nat × Bool × Bool
  | 0, _, k => (k, false, false)
  | n + 1, s, k => match stepW tbl s with
    | some s' => countW tbl n s' (k + 1)
    | none => (k, true, match s.1 with | .done _ => true | _ => false)
'''


def probe_text(d):
    wc, N = d['wc'], d['N']
    return '''/-
  STATUS-vir row 877 step main (declared probe, NOT of record; GENERATED by tools/mk_wit_dn_m2_main.py --probe): by the INTERPRETER
  only, at M2's statement start state (X86DnM2's resource-exit disjunct at D4: %(MAP)s) and layout %(LY)s
  (X86WitDnM2, row 876): the word machine's step count from the main code, whether it stops at `done`, and
  `okRun %(LY)s tbl n s0DnM2` at n = %(WC)d, %(WC1)d and %(N)d. Step M (bf-1047) counted %(WC)d steps at a probe-local store
  with the same contents; this reads the statement's own start state. Fuel %(N)d: %(WHY)s.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.X86WitDnM2Run
import Brownfield.S2B.WRunOk

namespace Brownfield.WDnM2C
%(OPEN1)s
open Brownfield.WRD

def s0DnM2 : WSt × WMem :=
  %(S0)s

%(COUNTW)s
end Brownfield.WDnM2C

open Brownfield.WDnM2C VIRC Brownfield.S2BX Brownfield.S2BS Brownfield.S2BDnM2 in
#eval countW %(TBL)s 20000000 s0DnM2 0

open Brownfield.WDnM2C VIRC Brownfield.S2BX Brownfield.S2BS Brownfield.S2BDnM2 Brownfield.WRD in
#eval (okRun %(LY)s %(TBL)s %(WC)d s0DnM2,
       okRun %(LY)s %(TBL)s %(WC1)d s0DnM2,
       okRun %(LY)s %(TBL)s %(N)d s0DnM2)
''' % dict(MAP=d['map'], LY=d['ly'], WC=wc, WC1=wc + 1, N=N, WHY=d['why'], OPEN1=d['open1'], S0=d['s0'], COUNTW=COUNTW,
           TBL=d['tbl'])


def main_text(d, log):
    wc, N = d['wc'], d['N']
    mains = ''.join('''
/-- **The main side of `%(C)s` at D4's contents**: the x86 run reaches `done`, with words VRel-related to the source run's
    value%(OUT)s. No hypothesis, and no resource-exit branch. -/
def %(C)s_main_d4 := left_of_noRes %(C)s_closed_d4 (okRun_sound okDnM2)
''' % dict(C=c, OUT=' and the base and dest cells read back' if c.endswith('_out') else '') for c in d['closed'])
    prints = ''.join('#check @Brownfield.WDnM2K.%s_main_d4\n' % c for c in d['closed'])
    prints += '#print axioms Brownfield.WDnM2K.okDnM2\n'
    prints += ''.join('#print axioms Brownfield.WDnM2K.%s_main_d4\n' % c for c in d['closed'])
    return '''/-
  STATUS-vir row 877 step main (GENERATED by tools/mk_wit_dn_m2_main.py --main; do not edit): musl fix M2's WALK in the
  KERNEL. `okRun %(LY)s tbl %(N)d s0DnM2 = true` by `decide +kernel` (the interpreter, declared probe %(LOG)s: %(WC)d word steps
  to `done`; okRun false at %(WC)d, true at %(WC1)d and %(N)d). Then WRunOk's `left_of_noRes` takes each of X86WitDnM2Run's two
  closed statements (row 876) to its MAIN side: the x86 run reaches `done`, with no resource exit. Fuel %(N)d: %(WHY)s.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.X86WitDnM2Run
import Brownfield.S2B.WRunOk

namespace Brownfield.WDnM2K
%(OPEN1)s
open Brownfield.WRD %(RUNNS)s

def s0DnM2 : WSt × WMem :=
  %(S0)s

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The walk, decided by the kernel: no state of the word run has a reason to return RES at %(LY)s, and it stops. -/
theorem okDnM2 : okRun %(LY)s %(TBL)s %(N)d s0DnM2 = true := by decide +kernel
%(MAINS)s
end Brownfield.WDnM2K

%(PRINTS)s''' % dict(LY=d['ly'], N=N, LOG=log, WC=wc, WC1=wc + 1, WHY=d['why'], OPEN1=d['open1'], RUNNS=d['runns'],
                     S0=d['s0'], TBL=d['tbl'], MAINS=mains, PRINTS=prints)


def write_x(rel, text):
    p = os.path.join(HERE, rel)
    with open(p, 'x', encoding='utf-8') as f:
        f.write(text)
    print('wrote %s: %d lines' % (rel, text.count('\n')))


def main(argv):
    try:
        if argv[1:] == ['--probe']:
            d = derive()
            print('start state:', d['s0'])
            print('table:', d['tbl'], '· layout:', d['ly'], '· map:', d['map'])
            print('fuel:', d['why'])
            write_x('attempts/WalkDnM2Count.lean', probe_text(d))
            return 0
        if len(argv) == 3 and argv[1] == '--main':
            d = derive()
            log = read(argv[2]) if os.path.isabs(argv[2]) else read(os.path.join('logs', os.path.basename(argv[2])))
            name = os.path.splitext(os.path.basename(argv[2]))[0]
            for needle in ('saltbuild EXIT=0', '(%d, true, true)' % d['wc'], '(false, true, true)'):
                if log.count(needle) != 1:
                    raise Refused('probe log %s: %r occurs %d times' % (name, needle, log.count(needle)))
            lib = main_text(d, name)
            old = '[]).2 %d s0DnM2 = true := by decide +kernel' % d['N']
            if lib.count(old) != 1:
                raise Refused('red anchor: %d' % lib.count(old))
            red = lib.replace(old, '[]).2 1 s0DnM2 = true := by decide +kernel')
            red = red.replace('(GENERATED by tools/mk_wit_dn_m2_main.py --main; do not edit)',
                              "RED (GENERATED by tools/mk_wit_dn_m2_main.py --main): X86WitDnM2Main with ONE change, the walk's fuel "
                              '%d -> 1 (false, and small)' % d['N'], 1)
            write_x('Brownfield/S2B/X86WitDnM2Main.lean', lib)
            write_x('attempts/X86WitDnM2MainRed.lean', red)
            lines = red.splitlines()
            pos = [(i + 1, l.index('decide')) for i, l in enumerate(lines)
                   if '1 s0DnM2 = true := by decide +kernel' in l]
            print("red decide at (line, Lean's 0-based codepoint column):", pos)
            return 0
        print(__doc__)
        return 2
    except Refused as e:
        print('REFUSED:', e)
        return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
