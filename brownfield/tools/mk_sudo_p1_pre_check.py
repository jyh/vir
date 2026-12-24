#!/usr/bin/env python3
"""mk_sudo_p1_pre_check.py: row 1099 (PREDICTIONS-SUDO-BUFFER, addendum 1): the Lean `p1Pre` (Brownfield/SudoP1Pre.lean) against the C loop itself, object-SUDO/unescape_packed.c, run up to the access that is refused.

usage: python3 -I -B tools/mk_sudo_p1_pre_check.py [--check]      (any cwd; needs cc) writes attempts/SudoP1PreCheck.lean; --check: only says whether the file is what this would write      a few seconds
Exit of --check: 0 fresh, 1 STALE, 3 NOT CHECKED, for there is no cc on the path (row 1101; tools/check_generated.py counts that as not fresh).

The C is compiled at -O0. Each of its two buffers ends at a page that cannot be touched, so the first access behind one of them is caught, and `user_args` can be read then. It starts as 0xEE, a value that no string here has: so each cell that was written shows, a 0 too.
Every string over {NUL, backslash, space, tab, a, 200} of length 1 to 4, 1,554 of them, each with k = 1, 2, 3 and 4, in a `user_args` of 16 cells, which is room enough: a call returns, or it is refused at the first cell behind `from`.
A string's row is one number: for each k a digit of base 16 for each byte that `user_args` holds, then 7 if the call returned and 8 if it was refused. (Where it returns, the last space has been overwritten with a NUL.)
LIMITS: six byte values, four cells of `from`; -O0 and one compiler; a buffer that is too short is not in it (s4/sudo_p1_checked.py has those, with the machine code); k = 0 is outside, there the C writes in front of the buffer.
"""
import itertools
import os
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
BF = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(BF, 'attempts', 'SudoP1PreCheck.lean')
ALPHA = (0, 92, 32, 9, 97, 200)
DIGIT = {0: 1, 92: 2, 32: 3, 9: 4, 97: 5, 200: 6}
RETURNED, REFUSED, ROOM, FILL = 7, 8, 16, 0xEE

DRIVER = r'''#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
char *unescape_packed(char *user_args, size_t size, char *from, size_t k);
static sigjmp_buf env; static char *volatile bad;
static void on(int s, siginfo_t *i, void *u) { (void)s; (void)u; bad = i->si_addr; siglongjmp(env, 1); }
static char *page(long P) {   /* two pages that can be used and one behind them that cannot */
  char *p = mmap(0, 3 * P, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED || mprotect(p + 2 * P, P, PROT_NONE)) _exit(4);
  return p + 2 * P;
}
int main(void) {   /* a job: size, k, n of 4 bytes each, then n bytes; a record: how it ended, 8 cells in front of user_args, user_args */
  long P = sysconf(_SC_PAGESIZE); char *fe = page(P), *ue = page(P);
  struct sigaction a; memset(&a, 0, sizeof a); a.sa_sigaction = on; a.sa_flags = SA_SIGINFO;
  sigaction(SIGSEGV, &a, 0); sigaction(SIGBUS, &a, 0);
  uint32_t h[3];
  while (fread(h, 4, 3, stdin) == 3) {
    char *volatile from = fe - h[2], *volatile ua = ue - h[0]; volatile unsigned char how;
    if (h[0] > 4096 || h[2] > 4096 || fread(from, 1, h[2], stdin) != h[2]) return 3;
    memset(ua - 8, 0xEE, h[0] + 8);
    if (sigsetjmp(env, 1) == 0) how = unescape_packed(ua, h[0], from, h[1]) == ua ? 7 : 1;
    else how = bad == fe ? 8 : 2;   /* refused at the first cell behind from; or elsewhere */
    unsigned char w = how; fwrite(&w, 1, 1, stdout); fwrite(ua - 8, 1, h[0] + 8, stdout);
  }
  return 0;
}
'''


def the_c(jobs):
    """[(how, the bytes that user_args holds)] for jobs (k, string)"""
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(d, 'driver.c'), 'x', encoding='utf-8') as f:
            f.write(DRIVER)
        subprocess.run(['cc', '-O0', '-w', os.path.join(d, 'driver.c'), os.path.join(BF, 'object-SUDO', 'unescape_packed.c'), '-o', os.path.join(d, 'driver')], check=True)
        o = subprocess.run([os.path.join(d, 'driver')], input=b''.join(struct.pack('<III', ROOM, k, len(l)) + bytes(l) for k, l in jobs), capture_output=True, check=True).stdout
    n = 1 + 8 + ROOM
    assert len(o) == n * len(jobs), len(o)
    out = []
    for i in range(len(jobs)):
        how, front, u = o[n * i], o[n * i + 1:n * i + 9], list(o[n * i + 9:n * i + n])
        m = u.index(FILL)
        assert how in (RETURNED, REFUSED) and set(front) == {FILL} == set(u[m:]), (jobs[i], how, u)
        out.append((how, u[:m]))
    return out


def text():
    strs = [l for n in range(1, 5) for l in itertools.product(ALPHA, repeat=n)]
    assert len(strs) == 1554
    R = the_c([(k, l) for l in strs for k in range(1, 5)])
    rows = []
    for i in range(len(strs)):
        n = 0
        for how, u in R[4 * i:4 * i + 4]:
            for d in [DIGIT[b] for b in u] + [how]:
                n = n * 16 + d
        rows.append(n)
    refused = sum(how == REFUSED for how, _ in R)
    lines = [', '.join(map(str, rows[i:i + 12])) for i in range(0, len(rows), 12)]
    return '''/-
  GENERATED by tools/mk_sudo_p1_pre_check.py (row 1099). Do not edit; regenerate. Nothing imports this file.
  The Lean `p1Pre` against the C loop, object-SUDO/unescape_packed.c, run up to the access that is refused: every string over {NUL, backslash, space, tab, a, 200} of length 1 to 4 in `from`, k = 1 to 4: 1,554 strings, 6,216 calls, REFUSEDCALLS of them refused at a read behind `from`.
  A row is a string's four results as digits of base 16: 1 to 6 the bytes that `user_args` holds, 7 the call returned, 8 it was refused. Where it returns, the last space has been overwritten with a NUL.
  Predicted: `saltbuild EXIT=0`, no axiom.
-/
import Brownfield.SudoP1Pre

namespace Brownfield.UPB.Check
open Brownfield.SP1 (p1Out)

def digit : Nat → Nat
  | 0 => 1
  | 92 => 2
  | 32 => 3
  | 9 => 4
  | 97 => 5
  | 200 => 6
  | _ => 15

def put (n : Nat) (s : List Nat) : Nat := s.foldl (fun n b => n * 16 + digit b) n

/-- What `user_args` holds in the end, and how the call ended. -/
def enc (l : List Nat) (n k : Nat) : Nat :=
  match p1Out l k with
  | some _ => put n ((p1Pre l k).dropLast ++ [0]) * 16 + 7
  | none => put n (p1Pre l k) * 16 + 8

def row (l : List Nat) : Nat := enc l (enc l (enc l (enc l 0 1) 2) 3) 4

/-- The strings of length n, in the tool's order. -/
def strs : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => [0, 92, 32, 9, 97, 200].flatMap fun b => (strs n).map (b :: ·)

def all : List (List Nat) := [1, 2, 3, 4].flatMap strs

def agree : List (List Nat) → List Nat → Bool
  | [], [] => true
  | l :: ls, r :: rs => Nat.beq (row l) r && agree ls rs
  | _, _ => false

set_option maxRecDepth 100000 in
def rows : List Nat := [
  ROWS]

/-- **Every row is the C's.** -/
theorem pre_is_the_c : agree all rows = true := by decide +kernel

/-- And the comparison sees one wrong row, wherever it is. -/
example : [0, 1, 700, 1553].all (fun i => !agree all (rows.modify i (· + 1))) = true := by decide +kernel

example : rows.length = 1554 := by decide +kernel

end Brownfield.UPB.Check

#print axioms Brownfield.UPB.Check.pre_is_the_c
'''.replace('REFUSEDCALLS', '{:,}'.format(refused)).replace('ROWS', ',\n  '.join(lines))


def main(argv):
    if argv[1:] not in ([], ['--check']):
        print(__doc__)
        return 2
    if shutil.which('cc') is None:
        print('NOT CHECKED: no C compiler (cc) on the path')
        return 3
    t = text()
    if argv[1:]:
        same = os.path.exists(OUT) and open(OUT, encoding='utf-8').read() == t
        print('fresh' if same else 'STALE')
        return 0 if same else 1
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(t)
    print('wrote %s: %d bytes' % (os.path.basename(OUT), len(t)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
