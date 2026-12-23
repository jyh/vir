#!/usr/bin/env python3
"""mk_wrap_reds.py OUT   (rows 1000 and 1001, PREDICTIONS-WRAPPER addendum 2): the Lean controls WX3 and WX4 of the wrapper, as copies of its files.
Each copy is the body of one file (from `namespace Brownfield.WR` to its `end`) in a namespace nested in Brownfield.WR, so that its own names shadow the
originals and everything else resolves as in the file. The unchanged copies WX0e (WrapEpi.lean) and WX0r (WrapRep.lean) must not fail.
  WX3: the epilogue takes r12 back from a cell of the function's own operand buffer ([r14 + 8]) and not from its save slot ([rbx + 48]); `epiLd_regs`
       says so, so that it still holds, and the red must be in `epi_run`, where r12 is claimed to be the saved one.
  WX4: `BufApart` without its second half (that the bytes of buf lie below w or above the copy): the red must be in `read_mem3`, the byte of buf read
       under the three blocks below the copy.
Every replacement must match exactly once, or nothing is written. Prints, for each copy, its first and last line in OUT and the lines the pin names.

mk_wrap_reds.py OUT WX0l WX2   (PREDICTIONS-WRAPPER addendum 3): only the copies named, from LATER, in a file that imports Brownfield.WrapLdS.
  WX0l: WrapLoop.lean unchanged; it must not fail.
  WX2:  WrapLoop.lean with the loop's byte load `movsx` in place of `movzx`, and its step lemma `stepP_ldbI` the sign-extending one, proved as
        `stepP_ldbS` is in WrapLdS.lean (bf-1193 green), so that it still holds: the red must be in `copy_loop`, where the register after the
        load is claimed to be the cell (`cellOf`, the zero extension). The default (no names) writes addendum 2's file as before.

mk_wrap_reds.py OUT WX0s WX1   (PREDICTIONS-WRAPPER addendum 4), in a file that imports Brownfield.WrapRun: each copy is `proSet`, `proL` and
`pro_set` of WrapPro.lean (the rest of WrapPro is the library's) and the whole body of WrapRun.lean, in one namespace.
  WX0s: unchanged; it must not fail.
  WX1:  the loop stops one byte early: after ENV's length word is stored, the prologue sets rdx := rdx - 1 (`lea rdx, [rdx - 1]`), so the
        loop's bound is len - 1; `pro_set` says so, so that it still holds. `copy_loop` is generic in its bound, so the red must be in
        `wrap_run`, where copy_loop is given its bound: rdx = len after the prologue."""
import os, sys

here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EPI = ('WrapEpi', [
    ('.ld .r12 .rbx (BitVec.ofNat 64 48)', '.ld .r12 .r14 (BitVec.ofNat 64 8)'),
    ('(execL C epiLd s).regs.get .r12 = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 48)',
     '(execL C epiLd s).regs.get .r12 = rd s.mem (s.regs.get .r14 + BitVec.ofNat 64 8)')])
REP = ('WrapRep', [
    ('(buf.toNat + n ≤ w.toNat ∨ w.toNat + 4504 + 8 * (n + 1) ≤ buf.toNat)', 'True')])
COPIES = [('WX0e', ('WrapEpi', [])), ('WX0r', ('WrapRep', [])), ('WX3', EPI), ('WX4', REP)]
LOOP = ('WrapLoop', [
    ('/-- `movzx r, byte [b + i]`. -/', '/-- WX2: `movsx r, byte [b + i]`. -/'),
    ('/-- The byte load: one byte at `b + i`, zero-extended into r. -/', '/-- WX2: the byte load, one byte at `b + i` SIGN-extended into r (as `stepP_ldbS`). -/'),
    ('.op (.movx .zero .q .b r (.mem', '.op (.movx .sign .q .b r (.mem'),
    ('s.regs.set r ((s.mem.read (s.regs.get b + s.regs.get i)).setWidth 64)',
     's.regs.set r (Value.sext .b ((s.mem.read (s.regs.get b + s.regs.get i)).setWidth 64))'),
    ('rw [step_movx_memsrc .zero .q .b r _ (live_of hs) rfl]', 'rw [step_movx_memsrc .sign .q .b r _ (live_of hs) rfl]'),
    ('simp [Ea.offset, Scale.toVal, Value.writeView, Value.zext, Value.trunc, Size.mask, Cpu.readMem, Mem.readSize, Size.bytes, Mem.readN,\n'
     '    setWidth_and_255, nxt, AI.size]',
     'simp [Ea.offset, Scale.toVal, Value.writeView, Cpu.readMem, Mem.readSize, Size.bytes, Mem.readN, nxt, AI.size]')])
# WX1 (addendum 4): of WrapPro.lean only `proSet`, `proL` and `pro_set` are copied, so that everything else (rS, fenv, fcb, savReg, pro_save)
# is the library's own and the memory forms of WrapMem/WrapRep match by name; WrapRun.lean's body is copied whole beside them.
PRO_CUTS = [('def proSet : List SL :=', '/-- The two words of the control block. -/'),
            ('set_option maxRecDepth 200000 in\ntheorem pro_set ', 'end Brownfield.WR\n')]
PRORUN = [('WrapPro', PRO_CUTS), ('WrapRun', None)]
# Addendum 5: addendum 4's copies of `tail_call` timed out (bf-1195); the library's own uses 199,826 of its 200,000 heartbeats (bf-1196,
# elaboration only). So of WrapRun.lean only `wrap_run` is copied; `tailL`, `tail_call` and `putN_zero` are the library's.
PROWRAP = [('WrapPro', PRO_CUTS), ('WrapRun', [('set_option maxRecDepth 200000 in\n/-- **wrap_run.** -/', 'end Brownfield.WR\n')])]
EARLY = [
    ('.st .r12 (slot 5) .rdx, .movi .rax (BitVec.ofNat 64 0)]',
     '.st .r12 (slot 5) .rdx, .lea .rdx .rdx (BitVec.ofNat 64 18446744073709551615), .movi .rax (BitVec.ofNat 64 0)]'),
    ('(execL C proSet s).regs.get .rdx = s.regs.get .rdx := by',
     '(execL C proSet s).regs.get .rdx = s.regs.get .rdx + BitVec.ofNat 64 18446744073709551615 := by')]
# name -> (parts, changes, import, addendum); a part is (file, None for the whole body, or the [from, to) slices kept).
LATER = {'WX0l': ([('WrapLoop', None)], [], 'Brownfield.WrapLdS', 3), 'WX2': ([('WrapLoop', None)], LOOP[1], 'Brownfield.WrapLdS', 3),
         'WX0s': (PRORUN, [], 'Brownfield.WrapRun', 4), 'WX1': (PRORUN, EARLY, 'Brownfield.WrapRun', 4),
         'WX0w': (PROWRAP, [], 'Brownfield.WrapRun', 5), 'WX1w': (PROWRAP, EARLY, 'Brownfield.WrapRun', 5)}
MARK = {'WX3': ['have g12 '], 'WX4': ['theorem read_mem3 ', 'theorem cell_eq '],
        'WX2': ['theorem stepP_ldbI ', 'theorem copy_loop ', 'have r8v ', 'exact putN_read_byte _ _ _ _ j'],
        'WX1': ['def proSet ', 'theorem pro_set ', 'theorem wrap_run ', 'have s1rdx ', 'obtain ⟨f1, f2, f3, f4, f5⟩ := copy_loop'],
        'WX1w': ['def proSet ', 'theorem pro_set ', 'theorem wrap_run ', 'have s1rdx ', 'obtain ⟨f1, f2, f3, f4, f5⟩ := copy_loop']}


def body(name, cuts=None):
    t = open(f'{here}/Brownfield/{name}.lean', encoding='utf-8').read()
    i, j = t.index('namespace Brownfield.WR\n'), t.index('end Brownfield.WR\n')
    b = t[i:j + len('end Brownfield.WR\n')]
    if cuts is None:
        return b
    head = b[:b.index('\n', b.index('\nopen ') + 1) + 1]
    keep = []
    for x, y in cuts:
        assert b.count(x) == 1 and b.count(y) == 1 and b.index(x) < b.index(y), (name, x, y)
        keep.append(b[b.index(x):b.index(y)])
    return head + '\n' + ''.join(keep) + 'end Brownfield.WR\n'


def main():
    out, ids = sys.argv[1], sys.argv[2:]
    if not ids:
        text = ('/-\n  GENERATED by tools/mk_wrap_reds.py (PREDICTIONS-WRAPPER addendum 2). Do not edit; regenerate. Not imported by the library.\n'
                '  WX0e and WX0r must not fail; WX3 and WX4 must fail where the pin says.\n-/\nimport Brownfield.WrapWit\n\n')
        copies = [(rid, ([(name, None)], subs)) for rid, (name, subs) in COPIES]
    else:
        assert len(set(ids)) == len(ids) and all(i in LATER for i in ids), ('names must be distinct and from LATER', ids, sorted(LATER))
        imps, adds = sorted({LATER[i][2] for i in ids}), {LATER[i][3] for i in ids}
        assert len(adds) == 1, ('one addendum per file', ids, adds)
        copies = [(i, LATER[i][:2]) for i in ids]
        green = ' and '.join(i for i in ids if not LATER[i][1])
        red = ' and '.join(i for i in ids if LATER[i][1])
        text = (f'/-\n  GENERATED by tools/mk_wrap_reds.py (PREDICTIONS-WRAPPER addendum {adds.pop()}). Do not edit; regenerate. Not imported by the library.\n'
                f'  {green} must not fail; {red} must fail where the pin says.\n-/\n' + ''.join(f'import {m}\n' for m in imps) + '\n')
    for rid, (parts, subs) in copies:
        s = '\n'.join(body(f, cuts) for f, cuts in parts)
        name = ' + '.join(f if cuts is None else f'{f} (part)' for f, cuts in parts)
        assert s.count('Brownfield.WR.') == 0, (rid, 'a qualified name inside the body')
        assert s.count('namespace Brownfield.WR\n') == len(parts) and s.count('end Brownfield.WR\n') == len(parts), rid
        s = s.replace('namespace Brownfield.WR\n', f'namespace Brownfield.WR.{rid}\n').replace('end Brownfield.WR\n', f'end Brownfield.WR.{rid}\n')
        for a, b in subs:
            assert s.count(a) == 1, (rid, s.count(a), a)
            s = s.replace(a, b)
        first = text.count('\n') + 1
        text += s + '\n'
        last = text.count('\n')
        lines = text.split('\n')
        marks = {m: [k + 1 for k in range(first - 1, last) if lines[k].lstrip().startswith(m)] for m in MARK.get(rid, [])}
        print(f'{rid}: {name}.lean, lines {first} to {last}; changes {len(subs)}; {marks}')
    if os.path.exists(out):
        print('REFUSED: exists', out)
        sys.exit(3)
    open(out, 'x', encoding='utf-8').write(text)
    print('written', out, text.count('\n'), 'lines')


main()
