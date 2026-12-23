"""STATUS-vir row 890: the comparator's two mutants, each an edit that must match exactly once (else REFUSED, rc 1).
  FIX6  S6's C with musl v1.1.8's two hunks (obj/musl_inet_pton_v118.c against v117: `ip[i&7]` at both stores, and
        `if (i==7) return 0;` after the '::' branch's end-of-string test), compiled by the kit's clang line: mut/FIX6.O0.ll.
  SHR0  S6's IR with its ONE `ashr i32 %conv200, 8` (C's `ip[j]>>8`) shifted by 0: mut/SHR0.O0.ll.
usage (from diff890/): python3 -I mk_mutants_890.py   (writes mut/; refuses to overwrite)"""
import os
import subprocess
import sys

OBJ = os.path.join('..', 'obj')
S6C = open(os.path.join(OBJ, 'musl_inet_pton_v117__S6.c'), encoding='utf-8').read()
S6L = open(os.path.join(OBJ, 'musl_inet_pton_v117__S6.O0.ll'), encoding='utf-8').read()
FIX = [('\t\t\tip[i]=0;\n\t\t\tif (!*++s) break;\n', '\t\t\tip[i&7]=0;\n\t\t\tif (!*++s) break;\n\t\t\tif (i==7) return 0;\n'),
       ('\t\tip[i] = v;\n', '\t\tip[i&7] = v;\n')]
SHR = [('%shr = ashr i32 %conv200, 8,', '%shr = ashr i32 %conv200, 0,')]


def edit(text, subs, name):
    for old, new in subs:
        if text.count(old) != 1:
            sys.exit('REFUSED: %s edit %r matches %d times, not 1' % (name, old, text.count(old)))
        text = text.replace(old, new)
    return text


os.mkdir('mut')
with open(os.path.join('mut', 'FIX6.c'), 'x', encoding='utf-8') as f:
    f.write('/* MUTANT (row 890), NOT AN OBJECT OF RECORD: S6 with musl v1.1.8\'s two hunks */\n' + edit(S6C, FIX, 'FIX6'))
here = os.path.abspath('mut')
r = subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                    '-fdebug-prefix-map=%s=.' % here, '-o', 'FIX6.O0.ll', 'FIX6.c'], cwd='mut', capture_output=True, text=True)
print('FIX6 clang rc=%d%s' % (r.returncode, (' ' + r.stderr.strip()[:200]) if r.returncode else ''))
with open(os.path.join('mut', 'SHR0.O0.ll'), 'x', encoding='utf-8') as f:
    f.write(edit(S6L, SHR, 'SHR0'))
print('SHR0 written: 1 edit')
sys.exit(r.returncode)
