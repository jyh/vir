#!/usr/bin/env python3
"""harm_in_c.py: row 1105 (the non-author read of RESULTS-CARES-HARM and RESULTS-SUDO-HARM): what the two libraries' OWN C does on the calls that those pages are about, beside what the cut-out functions do.

usage: python3 -I -B s4/harm_in_c.py WORK      (any cwd; WORK must not exist)      a few seconds; needs `cc`

  HC1  c-ares 1.11.0's whole function, `ares_create_query` from the upstream file as it is, with its `ares_malloc` in an arena that holds a pattern, on the 5,471 names of tools/cares_native.py, for two classes: on which names a byte is written behind the allocation, how many bytes, and which.
       The cut-out writer has a buffer of its own, of the bytes that 1.11.0 counts for the name. In the library those are the front of ONE allocation: 12 bytes of header before them, 4 of type and class behind them.
  HC2  sudo's loop with sudo's own header (each argument at its own pointer) against the packed loop of this layer, on the inputs of sudo_test.py: they leave the same cells wherever no argument but the last one is hit.
  HC3  the call of `cve_2021_3156_pair` (`\\`, `a`, then `bc`) and the one with the arguments the other way round (`a`, `\\`, then `bc`): the two headers in C, and the bytes of image/sudo-orig and image/sudo-origchk.
Controls: HC1 needs a byte of the class's own value behind the allocation, for two classes, and none on a name that fits; HC2 has to see the two loops differ on inputs where an earlier argument is hit.
LIMITS: the header files that the c-ares file includes are stand-ins, written here, but for ares_dns.h, which is 1.12.0's and byte for byte 1.11.0's too (compared with the file of the tag cares-1_11_0 on 2026-12-22, row 1110); without EDNS (`max_udp_size` 0), except for one call. HC3's image runs are under Rosetta 2 on this kind of machine. Tests, and no proofs.
"""
import os
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
top = os.path.dirname(here)
OBJ = os.path.join(top, 'object-CARES')
STUBS = {
    'ares_setup.h': '#include <stdlib.h>\n#include <string.h>\n#include <netinet/in.h>\n#define HAVE_NETINET_IN_H 1\n#define HAVE_ARPA_NAMESER_H 1\n#define BIND_8_COMPAT 1\n',
    'ares.h': '#define ARES_SUCCESS 0\n#define ARES_EBADNAME 8\n#define ARES_ENOMEM 15\n',
    'ares_private.h': '#define EDNSFIXEDSZ 11\nextern void *arena_malloc(size_t);\n#define ares_malloc arena_malloc\n',
}
MAIN = r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int ares_create_query(const char *name, int dnsclass, int type, unsigned short id, int rd, unsigned char **buf, int *buflen, int max_udp_size);
static unsigned char arena[8192]; static size_t asked;
void *arena_malloc(size_t n) { asked = n; memset(arena, 0xA5, sizeof arena); return arena; }
/* a call: class, udp, n (4 bytes each), n bytes of the name; prints: rc, the allocation, then the bytes behind it that changed, as place:value */
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "rb"); uint32_t h[3]; char nm[4096];
  if (!f) return 9;
  while (fread(h, 4, 3, f) == 3) {
    unsigned char *b; int len, any = 0;
    if (h[2] >= sizeof nm || fread(nm, 1, h[2], f) != h[2]) return 9;
    nm[h[2]] = 0; asked = 0; memset(arena, 0xA5, sizeof arena);
    int rc = ares_create_query(nm, (int)h[0], 1, 0x1234, 1, &b, &len, (int)h[1]);
    printf("%d\t%zu\t", rc, asked);
    for (size_t i = asked; i < sizeof arena; i++) if (arena[i] != 0xA5) printf("%s%zu:%d", any++ ? "," : "", i - asked, arena[i]);
    printf("%s\n", any ? "" : "-");
  }
  return 0;
}
'''


def whole(work, calls):
    """[(rc, allocated, {place behind the allocation: value})] of 1.11.0's own function"""
    inc = os.path.join(work, 'inc')
    os.makedirs(inc)
    for name, text in STUBS.items():
        open(os.path.join(inc, name), 'x').write(text)
    open(os.path.join(inc, 'ares_dns.h'), 'x').write(open(os.path.join(OBJ, 'ares_dns.h.cares-1_12_0.upstream'), encoding='utf-8').read())
    src = os.path.join(work, 'ares_create_query.c')
    open(src, 'x').write(open(os.path.join(OBJ, 'ares_create_query.c.cares-1_11_0.upstream'), encoding='utf-8').read())
    open(os.path.join(work, 'main.c'), 'x').write(MAIN)
    exe = os.path.join(work, 'whole')
    subprocess.run(['cc', '-O0', '-w', '-I' + inc, src, os.path.join(work, 'main.c'), '-o', exe], check=True)
    jobs = os.path.join(work, 'names.bin')
    with open(jobs, 'xb') as f:
        for cls, udp, nm in calls:
            f.write(struct.pack('<III', cls, udp, len(nm)) + nm)
    rows = [l.split('\t') for l in subprocess.run([exe, jobs], capture_output=True, text=True, check=True).stdout.splitlines()]
    assert len(rows) == len(calls)
    return [(int(a), int(b), {} if c == '-' else {int(x.split(':')[0]): int(x.split(':')[1]) for x in c.split(',')}) for a, b, c in rows]


def main(work):
    sys.path[:0] = [here, os.path.join(top, 'tools')]
    import cares_native as CN
    import sudo_test as T
    os.makedirs(work)
    names = [bytes(n) for n in CN.names()]
    short = [n for n in names if len(CN_enc(n)) > CN.count_p1(list(n))]
    ok = len(names) == 5471 and len(short) == 191

    # HC1
    R = whole(work, [(c, 0, n) for c in (1, 3) for n in names] + [(1, 1280, b'\\.')])
    for k, c in enumerate((1, 3)):
        r = R[k * len(names):(k + 1) * len(names)]
        out = [n for n, x in zip(names, r) if x[2]]
        one = sum(x[2] == {0: c} for x in r)
        print('HC1  c-ares 1.11.0, the whole function, class %d: a byte behind the allocation on %d of %d names, one byte with the class\'s value on %d of these; they are the names whose bytes are more than 1.11.0 counts: %s' % (c, len(out), len(names), one, out == short))
        ok &= len(out) == one == 191 and out == short
    print('     with EDNS, the name `\\.`: %d allocated, behind them %s' % R[-1][1:])
    ok &= R[-1][2] == {0: 0}

    # HC2
    def own(x):
        size, k, m = x
        s, to, p = T.Run(x), 0, 0
        for _ in range(k):
            f = p
            p = m.index(b'\0', p) + 1
            while s.rd(f):
                if s.rd(f) == T.BACK and s.rd(f + 1) not in T.SPACE:
                    f += 1
                s.wr(to, s.rd(f))
                to, f = to + 1, f + 1
            s.wr(to, 32)
            to += 1
        s.wr(to - 1, 0)
        return s, 1

    def early(x):
        """an argument that is not the last is hit"""
        size, k, m = x
        a = m.split(b'\0')[:k]
        return k > 1 and any(T.has_bug((0, 1, b + b'\0')) for b in a[:-1])

    I = list(T.inputs().values())
    A = [T.packed([b'\\', b'a'], b'bc'), T.packed([b'a', b'\\'], b'bc')]
    same = [own(x)[0].w == T.c_orig(x)[0].w for x in I]
    bug = [T.has_bug(x) for x in I]
    first = [early(x) for x in I]
    last = [b and not e for b, e in zip(bug, first)]
    print('HC2  %d inputs, %d with the bug. An argument before the last is hit on %d: the two loops leave the same cells on %d of them. Only the last is hit on %d: the same on %d. No bug, %d: the same on %d' % (
        len(I), sum(bug), sum(first), sum(s and e for s, e in zip(same, first)), sum(last), sum(s and l for s, l in zip(same, last)), len(I) - sum(bug), sum(s and not b for s, b in zip(same, bug))))
    ok &= all(s for s, e in zip(same, first) if not e) and not all(s for s, e in zip(same, first) if e)

    # HC3
    arch = ['-arch', 'x86_64'] if sys.platform == 'darwin' else []
    subprocess.run(['cc', *arch, '-O1', '-Wall', here + '/run_sudo.c', '-o', work + '/run_sudo'], check=True)
    P, C = (T.call(work, here + '/image', n, A) for n in ('orig', 'origchk'))

    def cells(w, size):
        return [w.get(i, 0 if i < size else None) for i in range(size + 3)]

    for x, p, c in zip(A, P, C):
        print('HC3  %-14s sudo\'s own header %s; packed %s; image/sudo-orig %s %s; image/sudo-origchk %s, behind the buffer %s' % (
            x[2], cells(own(x)[0].w, x[0]), cells(T.c_orig(x)[0].w, x[0]), p[0], cells(p[2], x[0]), c[0], T.outside(x, c[2]) or 'nothing'))
        ok &= p[0] == 'DONE' and cells(p[2], x[0]) == cells(T.c_orig(x)[0].w, x[0]) and c[0] == 'FAULT' and not T.outside(x, c[2])
    ok &= own(A[0])[0].w != T.c_orig(A[0])[0].w and own(A[1])[0].w == T.c_orig(A[1])[0].w
    print('HARM-IN-C-END', 'ok' if ok else 'NOT AS EXPECTED')
    return 0 if ok else 1


def CN_enc(n):
    """the bytes that the writer has written when it comes back, a refused name's too"""
    from cares_ran import enc
    return enc(list(n))[0]


if __name__ == '__main__':
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
