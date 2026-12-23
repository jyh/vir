#!/usr/bin/env python3
"""dn_d4_measure.py — STATUS-vir row 852 (PRICE-MUSL-DN-X86-WITNESS): read S1b's D4 instance from Brownfield/GreenDnJ.lean
(its `def msgD4 …` lines) and print the x86 witness store's measures: cells, nonzero cells, the three DnClaim premises, the
argument words. Python only, no Lean.

usage: python3 -I tools/dn_d4_measure.py Brownfield/GreenDnJ.lean"""
import ast
import re
import sys

t = open(sys.argv[1], encoding='utf-8').read()


def val(name):
    m = re.search(r'^def %s : (?:List Int|Int) := (.*)$' % name, t, re.M)
    return ast.literal_eval(m.group(1))


msg, dest = val('msgD4'), val('destD4')
en, src, space, bB, bD = val('endD4'), val('srcD4'), val('spaceD4'), val('bBD4'), val('bDD4')
print('D4 msg', msg, 'len', len(msg), 'nonzero', sum(1 for x in msg if x != 0), 'max', max(msg))
print('D4 dest', dest, 'len', len(dest), 'constant fill' if len(set(dest)) == 1 else 'mixed', 'nonzero', sum(1 for x in dest if x))
print('D4 en src space', en, src, space, 'bases', bB, bD)
print('B1 0<=src<=en<=len:', 0 <= src <= en <= len(msg), 'SpaceOK:', 0 <= space < 2 ** 31 and len(dest) == space,
      'MsgLen:', en <= 65535)
print('cells written by the machine (nonzero, both regions):', sum(1 for x in msg if x) + sum(1 for x in dest if x))
print('argument words: 2 caps x (pointer, length) =', 2 * 2)
print('regions: 2, unions: 1 (W: 4 regions, 3 unions)')
m = re.search(r'theorem runD4 .*?:= by\s*\n(.*?)\n', t, re.S)
print('runD4 proof line:', m.group(1).strip()[:120] if m else None)
