#!/usr/bin/env python3
"""mk_two_pass_mem.py — row 1138 (PREDICTIONS-CARES-TWO-PASS): the text of `glueMem` and of its eight lemmas in Brownfield/S2B/TwoPass.lean, printed.

`glueMem len ret1 m` is the memory m after the seven words that the caller writes between the two passes, in the order of WRITES below. One lemma
per word reads it back: the writes behind it are peeled with `VIRBridge.readN_writeN_apart` (outermost first), each by a fact on two closed
addresses, and its own write is read by `VIRBridge.readN_writeN`. `glueMem_over` peels all seven for any address at or above 0x200130000020,
where the last of the seven words ends. The module holds this text between two marker comments. This tool has no compare mode: the module's
custody is its build log, and the block was compared with the module by `diff` at the pin (PREDICTIONS-CARES-TWO-PASS).

usage: python3 -I tools/mk_two_pass_mem.py   (prints the block)"""
import sys

# (lemma suffix, address, value, what it is)
WRITES = [
    ('ret', '0x2001100FFFF8', 'ret1', 'the return address'),
    ('envLow', '0x200130000010', '0x200100000000', 'the lower bound of the environment'),
    ('stkLow', '0x200130000018', '0x200110000000', 'the lower bound of the stack'),
    ('arg0', '0x2001000FFFE0', '0x200200001000', "the first argument: the name's address"),
    ('arg1', '0x2001000FFFE8', 'BitVec.ofNat 64 len', "the second argument: the name's number of cells"),
    ('arg2', '0x2001000FFFF0', '0x200300001000', "the third argument: the buffer's address"),
    ('arg3', '0x2001000FFFF8', 'm.readN 0x200120000000 8', 'the fourth argument, the size of the buffer: WHAT THE ANSWER CELL HOLDS'),
]
TOP = '0x200130000020'
BEGIN = '-- BEGIN tools/mk_two_pass_mem.py (generated; do not edit between the markers)\n'
END = '-- END tools/mk_two_pass_mem.py\n'


def block():
    assert len({a for _, a, _, _ in WRITES}) == len(WRITES), 'an address written twice'
    assert max(int(a, 16) for _, a, _, _ in WRITES) + 8 == int(TOP, 16), 'TOP is not the end of the highest word'
    t = 'm'
    for k, (_, a, v, _) in enumerate(WRITES):
        vv = v if ' ' not in v else '(' + v + ')'
        t = ('(' if k < len(WRITES) - 1 else '') + t + '.writeN ' + a + ' ' + vv + ' 8' + (')' if k < len(WRITES) - 1 else '')
    o = [BEGIN]
    o.append('/-- The memory after the seven words that the caller writes between the two passes, the last write outermost: '
             + '; '.join('%s (%s)' % (w, a) for _, a, _, w in WRITES) + '. -/\n')
    o.append('def glueMem (len : Nat) (ret1 : W) (m : X86.Mem) : X86.Mem :=\n  ' + t + '\n\n')
    for k, (nm, a, v, w) in enumerate(WRITES):
        o.append('/-- After the seven writes, %s is read back. -/\n' % w.split(':')[0].split(',')[0])
        o.append('theorem glueMem_%s (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN %s 8 = %s := by\n' % (nm, a, v))
        o.append('  unfold glueMem\n')
        later = WRITES[k + 1:]
        if later:
            o.append('  rw [' + ',\n    '.join("VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := %s) (a' := %s) (by decide +kernel))" % (b, a)
                                               for _, b, _, _ in reversed(later)) + ']\n')
        o.append('  exact VIRBridge.readN_writeN _ _ _\n\n')
    o.append('/-- **The seven writes leave every word at or above %s** (the end of the highest of the seven words). -/\n' % TOP)
    o.append('theorem glueMem_over (len : Nat) (ret1 : W) (m : X86.Mem) {a : W} (h1 : %s ≤ a.toNat) (h2 : a.toNat + 8 ≤ 2 ^ 64) :\n' % TOP)
    o.append('    (glueMem len ret1 m).readN a 8 = m.readN a 8 := by\n')
    for k, (_, a, _, _) in enumerate(WRITES):
        o.append('  have e%d : (%s : W).toNat = %s := by decide\n' % (k, a, a))
    o.append('  unfold glueMem\n')
    o.append('  rw [' + ',\n    '.join("VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := %s) (a' := a) (Or.inl ⟨by omega, h2⟩))" % b
                                       for _, b, _, _ in reversed(WRITES)) + ']\n')
    o.append(END)
    return ''.join(o)


if __name__ == '__main__':
    b = block()
    if len(sys.argv) != 1:
        print(__doc__)
        sys.exit(2)
    sys.stdout.write(b)
