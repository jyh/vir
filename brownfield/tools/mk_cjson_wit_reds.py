#!/usr/bin/env python3
"""mk_cjson_wit_reds.py: row 1053, the reds of the second witness (PREDICTIONS-CJSON-X86-WIT-REDS). It writes one file that
IMPORTS the built module S2B/X86WitCjB (the text " a") and holds four namespaces. Every copied line is taken from the module's
file and never retyped.

usage: python3 -I -B tools/mk_cjson_wit_reds.py          (run from brownfield/; writes attempts/CjsonWitReds.lean, 'x')
       python3 -I -B tools/mk_cjson_wit_reds.py --sites  (writes nothing; prints what the file would hold and its sites)

  K  stated_K        the module's stated theorem again, proved by the module's call                              GREEN (control)
     applied_K       the same statement, proved by the TEXT of the module's call                                 GREEN (control)
  L  memCjB          the module's memory with ONE change: the length word at env0 + 8 is 2 (the module writes 3)
     cpuCjB, repCjB  the module's text, now of that memory                                                       GREEN
     driverCall_L1   the module's driver call (length word 3) with its own proof text, of that machine           RED
     driverCall_L2   the same proof text at the length word 2, which that machine holds                          GREEN (control)
     applied_L2      the out theorem applied to that machine with driverCall_L2                                  RED
  O  stated_O        the module's stated theorem with the OLD buffer, 32, 97, 0, in the out clause               RED
  N  not_old         three words that read 97, 0, 0 do not read 32, 97, 0                                        GREEN
     stated_N        the module's stated theorem with one clause more: at that done state the old buffer's clause is false
                                                                                                                 GREEN
In L the names memCjB, cpuCjB and repCjB are declared again INSIDE the namespace, so the copied text reads them there
(innermost first) and reads everything else in the module.
Checks (refuse, rc 1): each block is found once; each OLD text is found once in its block and on one line; every copy
differs from its block in exactly the lines counted for it; the module holds exactly three `open` lines.
It prints, for each red, the line and the column that the predictions name.
LIMITS: it does not elaborate anything; whether a step fails where the predictions say is the build's to show. N's two
proofs are written here, not taken from a built file."""
import sys

SRC = 'Brownfield/S2B/X86WitCjB.lean'
OUT = 'attempts/CjsonWitReds.lean'
NS = 'Brownfield.S2BX.R1053W'

MEM_HEAD = 'def memCjB : X86.Mem :='
CPU_HEAD = 'def cpuCjB : X86.Cpu :='
REP_HEAD = 'theorem repCjB : '
DRV_HEAD = 'theorem driverCallCjB0 :'
CALL_HEAD = 'def cjson_minify_x86_out_reaches_b := '
STATED_HEAD = 'theorem cjson_minify_x86_out_reaches_b_stated :'

LEN_OLD = '    |>.writeN (layCjB.env0 + 8) (BitVec.ofNat 64 3) 8'
LEN_NEW = '    |>.writeN (layCjB.env0 + 8) (BitVec.ofNat 64 2) 8'
WORD_OLD = '[scaleLay p0Z, BitVec.ofNat 64 3]'
WORD_NEW = '[scaleLay p0Z, BitVec.ofNat 64 2]'
BUF_NEW_LIST = '[97, 0, 0]'
BUF_OLD_LIST = '[32, 97, 0]'
CALL_ARG_OLD = ' driverCallCjB rfl '
CALL_ARG_NEW = ' driverCall_L2 rfl '
ARM1 = '    | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel'
STATED_PROOF = '  cjson_minify_x86_out_reaches_b'
CLAUSE_MEM = '(X86.runP PCj mm cpuCjB).mem'


def refuse(msg):
    raise SystemExit('mk_cjson_wit_reds: REFUSED, ' + msg)


def block(lines, head):
    """The lines from the one that starts with `head` to the blank line behind it."""
    starts = [i for i, l in enumerate(lines) if l.startswith(head)]
    if len(starts) != 1:
        refuse('%s holds a line that starts with %r %d times' % (SRC, head, len(starts)))
    k = starts[0]
    e = k
    while e < len(lines) and lines[e] != '':
        e += 1
    if e >= len(lines):
        refuse('%s: no blank line behind %r' % (SRC, head))
    return lines[k:e]


def change(blk, old, new, what):
    """`blk` with `old` replaced by `new`; `old` is there exactly once, on one line."""
    hits = [i for i, l in enumerate(blk) if old in l]
    if len(hits) != 1 or blk[hits[0]].count(old) != 1 or '\n'.join(blk).count(old) != 1:
        refuse('%s: the text %r is not there exactly once, on one line' % (what, old))
    out = list(blk)
    out[hits[0]] = out[hits[0]].replace(old, new, 1)
    return out


def differ(a, b, n, what):
    d = sum(1 for x, y in zip(a, b) if x != y)
    if len(a) != len(b) or d != n:
        refuse('%s: %d lines differ from the module\'s block, %d were to' % (what, d, n))


def build():
    lines = open(SRC, encoding='utf-8').read().split('\n')
    opens = [l for l in lines if l.startswith('open ')]
    if len(opens) != 3:
        refuse('%s holds %d `open` lines' % (SRC, len(opens)))
    mem = block(lines, MEM_HEAD)
    cpu = block(lines, CPU_HEAD)
    rep = block(lines, REP_HEAD)
    drv = block(lines, DRV_HEAD)
    call = block(lines, CALL_HEAD)
    stated = block(lines, STATED_HEAD)
    if stated[-1] != STATED_PROOF or not stated[-2].endswith(' :='):
        refuse('the stated theorem does not end in its statement\'s last line and the call\'s name')
    if sum(1 for l in drv if l == ARM1) != 1:
        refuse('the driver call does not hold the arm of the second word exactly once')
    # the text of the call: the def's lines behind its `:=`, as a proof term
    call_term = ['  ' + call[0][len(CALL_HEAD):]] + ['  ' + l for l in call[1:]]
    statement = stated[1:-1]                      # the statement's lines, the last one ends in ` :=`

    def named(blk, old_head, new_head):
        if not blk[0].startswith(old_head):
            refuse('a block does not start with %r' % old_head)
        return [new_head + blk[0][len(old_head):]] + blk[1:]

    stated_K = named(stated, 'theorem cjson_minify_x86_out_reaches_b_stated', 'theorem stated_K')
    differ(stated, stated_K, 1, 'stated_K')
    applied_K = ['theorem applied_K :'] + statement + call_term

    mem_L = change(mem, LEN_OLD, LEN_NEW, 'memCjB')
    differ(mem, mem_L, 1, 'L.memCjB')
    drv_L1 = named(drv, 'theorem driverCallCjB0', 'theorem driverCall_L1')
    differ(drv, drv_L1, 1, 'driverCall_L1')
    drv_L2 = change(named(drv, 'theorem driverCallCjB0', 'theorem driverCall_L2'), WORD_OLD, WORD_NEW, 'driverCall_L2')
    differ(drv, drv_L2, 2, 'driverCall_L2')
    call_L2 = change(call_term, CALL_ARG_OLD, CALL_ARG_NEW, 'applied_L2')
    differ(call_term, call_L2, 1, 'applied_L2')
    applied_L2 = ['theorem applied_L2 :'] + statement + call_L2

    stated_O = change(named(stated, 'theorem cjson_minify_x86_out_reaches_b_stated', 'theorem stated_O'),
                      BUF_NEW_LIST, BUF_OLD_LIST, 'stated_O')
    differ(stated, stated_O, 2, 'stated_O')

    # N: the out clause, taken from the statement's last two lines
    cl = statement[-2].strip() + ' ' + statement[-1].strip()
    if not cl.startswith('∀ i : Nat, i < 3 → ') or not cl.endswith(') :=') or cl.count(CLAUSE_MEM) != 1 or cl.count(BUF_NEW_LIST) != 1:
        refuse('the out clause has another form than the one N is written for')
    clause_new = cl[:-len(') :=')]
    clause_old = clause_new.replace(BUF_NEW_LIST, BUF_OLD_LIST, 1)
    any_new = clause_new.replace(CLAUSE_MEM, 'm', 1)
    any_old = clause_old.replace(CLAUSE_MEM, 'm', 1)
    not_old = [
        'theorem not_old (m : X86.Mem)',
        '    (h : %s) :' % any_new,
        '    ¬ (%s) := by' % any_old,
        "  intro h'",
        "  exact absurd ((h 0 (by decide)).symm.trans (h' 0 (by decide))) (by decide +kernel)",
    ]
    stated_N = ['theorem stated_N :'] + statement[:-2] + [
        '          (%s) ∧' % clause_new,
        '          ¬ (%s)) := by' % clause_old,
        "  obtain ⟨σ', mm, ws, m', h1, h2, h3⟩ := cjson_minify_x86_out_reaches_b_stated",
        "  exact ⟨σ', mm, ws, m', h1, h2, h3, not_old _ h3⟩",
    ]

    body = [
        '/-',
        '  Row 1053, the reds of the second witness (PREDICTIONS-CJSON-X86-WIT-REDS; GENERATED by tools/mk_cjson_wit_reds.py, do not',
        '  edit). It imports the built module S2B/X86WitCjB (cJSON_Minify\'s x86 theorems at the one text " a") and copies lines of',
        '  that module\'s file into four namespaces:',
        '    K  the stated theorem again, by the module\'s call and by the text of that call: GREEN (controls)',
        '    L  a machine whose length word is 2, the module\'s machine in everything else: the module\'s driver call (word 3) of it',
        '       is RED; the same proof text at the word 2 is GREEN; the out theorem applied with that true call is RED',
        '    O  the stated theorem with the old buffer, 32, 97, 0, in the out clause: RED',
        '    N  at the done state of the stated theorem the old buffer\'s clause is false: GREEN',
        '  A red here shows that THIS PROOF TEXT does not prove the changed statement, or that this argument is not the premise',
        '  that the theorem asks for. It does not show what the machine of L does. This file is not a module of the library; it',
        '  is built alone.',
        '-/',
        'import Brownfield.S2B.X86WitCjB',
        '',
    ]
    sites = []

    def ns_open(letter):
        body.append('namespace %s.%s' % (NS, letter))
        body.extend(opens)
        body.append('')

    def ns_close(letter):
        body.append('end %s.%s' % (NS, letter))
        body.append('')

    def put(doc, blk):
        """Append a docstring and a block; return the 1-based line of the block's first line."""
        body.append('/-- %s -/' % doc)
        first = len(body) + 1
        body.extend(blk)
        body.append('')
        return first

    ns_open('K')
    put('Control: the module\'s stated theorem under another name.', stated_K)
    put('Control: the same statement, proved by the text of the module\'s call.', applied_K)
    ns_close('K')

    ns_open('L')
    put('The module\'s memory with ONE change: the length word at env0 + 8 is 2. The module writes 3, the cells of " a" and its NUL.', mem_L)
    put('The module\'s machine, over that memory.', cpu)
    put('The cells of the text are as in the module.', rep)
    f = put('RED: the module\'s driver call, at the length word 3, of the machine that holds 2.', drv_L1)
    at = [i for i, l in enumerate(drv_L1) if l == ARM1]
    sites.append(('L', 'driverCall_L1', f + at[0], ARM1.index('decide'), 'the `decide` of the second word'))
    put('Control: the same proof text at the length word 2, which this machine holds.', drv_L2)
    f = put('RED: the out theorem at " a" applied to this machine with its true driver call.', applied_L2)
    at = [i for i, l in enumerate(applied_L2) if CALL_ARG_NEW in l]
    if len(at) != 1:
        refuse('applied_L2 does not hold its driver call once')
    sites.append(('L', 'applied_L2', f + at[0], applied_L2[at[0]].index(CALL_ARG_NEW) + 1, 'the argument `driverCall_L2`'))
    ns_close('L')

    ns_open('O')
    f = put('RED: the stated theorem with the buffer of the START, 32, 97, 0, in the out clause.', stated_O)
    sites.append(('O', 'stated_O', f + len(stated_O) - 1, 2, 'the call\'s name'))
    ns_close('O')

    ns_open('N')
    put('Three words that read 97, 0, 0 do not read 32, 97, 0: the first cell tells.', not_old)
    put('The stated theorem with one clause more: at that done state the old buffer\'s clause is false.', stated_N)
    ns_close('N')

    for letter, name in [('K', 'stated_K'), ('K', 'applied_K'), ('L', 'repCjB'), ('L', 'driverCall_L1'), ('L', 'driverCall_L2'),
                         ('L', 'applied_L2'), ('O', 'stated_O'), ('N', 'not_old'), ('N', 'stated_N')]:
        body.append('#print axioms %s.%s.%s' % (NS, letter, name))
    return '\n'.join(body) + '\n', sites


def main():
    text, sites = build()
    dry = sys.argv[1:] == ['--sites']
    if sys.argv[1:] and not dry:
        refuse('usage: mk_cjson_wit_reds.py [--sites]')
    if not dry:
        with open(OUT, 'x', encoding='utf-8') as f:
            f.write(text)
    print('mk_cjson_wit_reds: %s %s, %d lines' % ('would write' if dry else 'wrote', OUT, text.count('\n')))
    for letter, name, line, col, what in sites:
        print('  %s %-14s RED at line %d, column %d (%s)' % (letter, name, line, col, what))
    return 0


if __name__ == '__main__':
    sys.exit(main())
