#!/usr/bin/env python3
"""extract_cares_whole.py — STATUS-vir row 783 step 1: c-ares `ares_create_query` at cares-1_12_0, the WHOLE function,
standalone, so SURVEY-MEMORY-C's constructs G1-G8 can be measured in its IR (no Lean).

usage: python3 -I extract_cares_whole.py DIR    (writes DIR/cares_create_query_whole.c; refuses any other blob; rc 0 ok)

Every line of the output is the upstream's, copied by range from these blobs (each checked by git's blob hash), except the
two deviations below:
  ares_create_query.c.cares-1_12_0.upstream 7f4c52d4: M.I.T.'s notice (its first comment) and the function, from
      `int ares_create_query(` to the closing `}` at column 0;
  ares_dns.h.cares-1_12_0.upstream 79f993b9: DNS__SET16BIT (with its continuation line) and the nine setter lines it uses;
  nameser.h.cares-1_11_0.upstream a0302fd3 (the same blob at cares-1_12_0): NS_MAXCDNAME, NS_MAXLABEL, NS_HFIXEDSZ,
      NS_QFIXEDSZ; the enums `__ns_type` and `__ns_opcode` whole; MAXCDNAME, MAXLABEL, HFIXEDSZ, QFIXEDSZ, QUERY, T_OPT;
  ares_private.h.cares-1_12_0.upstream 33a23e76: EDNSFIXEDSZ;
  ares.h.cares-1_12_0.upstream cbd30f64: ARES_SUCCESS, ARES_EBADNAME, ARES_ENOMEM.
Deviations: W1 `#define ares_malloc malloc` (ares_private.h declares `ares_malloc` as a hook pointer, which ares_library_init
sets to malloc by default); W2 <stdlib.h> and <string.h> in place of ares_setup.h's include chain.
"""
import hashlib
import os
import re
import sys

BLOBS = {'ares_create_query.c.cares-1_12_0.upstream': '7f4c52d41dfbf45f80addd9611c8665f7e543b73',
         'ares_dns.h.cares-1_12_0.upstream': '79f993b9048d08168dca564157ffd8d26be775ee',
         'nameser.h.cares-1_11_0.upstream': 'a0302fd39894e6c82eaafb0d681b10d443e54160',
         'ares_private.h.cares-1_12_0.upstream': '33a23e76d1abcf5138386d8632280c51d584220e',
         'ares.h.cares-1_12_0.upstream': 'cbd30f646547a56a46a9b7cd23a47d573b8d7a51'}


def blob_sha(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def read(d, name):
    data = open(os.path.join(d, name), 'rb').read()
    if blob_sha(data) != BLOBS[name]:
        sys.exit(f'REFUSED: {name} is blob {blob_sha(data)}, not {BLOBS[name]}')
    return data.decode('utf-8').split('\n')


def one(lines, rx, what):
    """The single line matching rx, with any backslash-continuation lines after it."""
    hits = [i for i, ln in enumerate(lines) if re.match(rx, ln)]
    if len(hits) != 1:
        sys.exit(f'REFUSED: {what}: {len(hits)} matches for {rx!r}')
    i, out = hits[0], [lines[hits[0]]]
    while out[-1].endswith('\\'):
        i += 1
        out.append(lines[i])
    return out


def live(lines):
    """Lines inside an `#if 0` … `#endif` (no nesting in ares_dns.h) blanked, indices kept: ares_dns.h defines DNS__SET16BIT
    twice, the second inside `#if 0` (its unaligned-access variant, never compiled)."""
    out, dead = [], False
    for ln in lines:
        if re.match(r'^#if 0\b', ln):
            dead = True
        out.append('' if dead else ln)
        if dead and re.match(r'^#endif\b', ln):
            dead = False
    return out


def block(lines, start_rx, end_rx, what):
    s = [i for i, ln in enumerate(lines) if re.match(start_rx, ln)]
    if len(s) != 1:
        sys.exit(f'REFUSED: {what}: {len(s)} starts')
    e = next((j for j in range(s[0], len(lines)) if re.match(end_rx, lines[j])), None)
    if e is None:
        sys.exit(f'REFUSED: {what}: no end')
    return lines[s[0]:e + 1]


def main(d):
    src = read(d, 'ares_create_query.c.cares-1_12_0.upstream')
    dns = live(read(d, 'ares_dns.h.cares-1_12_0.upstream'))
    ns = read(d, 'nameser.h.cares-1_11_0.upstream')
    priv = read(d, 'ares_private.h.cares-1_12_0.upstream')
    ares = read(d, 'ares.h.cares-1_12_0.upstream')
    notice = block(src, r'^/\* Copyright 1998', r'^.*\*/\s*$', 'notice')
    fn = block(src, r'^int ares_create_query\(', r'^}\s*$', 'function')
    out = notice + ['',
                    '/* Extracted by extract_cares_whole.py (STATUS-vir row 783 step 1) from c-ares ares_create_query.c at cares-1_12_0',
                    ' * (blob 7f4c52d41dfbf45f80addd9611c8665f7e543b73): the WHOLE function verbatim; every definition above it is',
                    ' * copied verbatim from the c-ares headers at the same tag (the script names each blob). Deviations: W1, W2. */',
                    '', '#include <stdlib.h>   /* W2 */', '#include <string.h>   /* W2 */', '',
                    '/* nameser.h (blob a0302fd3) */']
    for nm in ('NS_MAXCDNAME', 'NS_MAXLABEL', 'NS_HFIXEDSZ', 'NS_QFIXEDSZ'):
        out += one(ns, r'^#define ' + nm + r'\b', nm)
    out += block(ns, r'^typedef enum __ns_type \{', r'^\} ns_type;', 'ns_type')
    out += block(ns, r'^typedef enum __ns_opcode \{', r'^\} ns_opcode;', 'ns_opcode')
    for nm in ('MAXCDNAME', 'MAXLABEL', 'HFIXEDSZ', 'QFIXEDSZ', 'QUERY', 'T_OPT'):
        out += one(ns, r'^#define ' + nm + r'\b', nm)
    out += ['', '/* ares_private.h (blob 33a23e76) */'] + one(priv, r'^#define EDNSFIXEDSZ\b', 'EDNSFIXEDSZ')
    out += ['#define ares_malloc malloc   /* W1 */']
    out += ['', '/* ares.h (blob cbd30f64) */']
    for nm in ('ARES_SUCCESS', 'ARES_EBADNAME', 'ARES_ENOMEM'):
        out += one(ares, r'^#define ' + nm + r'\b', nm)
    out += ['', '/* ares_dns.h (blob 79f993b9) */'] + one(dns, r'^#define DNS__SET16BIT\(', 'DNS__SET16BIT')
    for nm in ('DNS_HEADER_SET_QID', 'DNS_HEADER_SET_OPCODE', 'DNS_HEADER_SET_RD', 'DNS_HEADER_SET_QDCOUNT',
               'DNS_HEADER_SET_ARCOUNT', 'DNS_QUESTION_SET_TYPE', 'DNS_QUESTION_SET_CLASS', 'DNS_RR_SET_TYPE',
               'DNS_RR_SET_CLASS'):
        out += one(dns, r'^#define ' + nm + r'\(', nm)
    out += [''] + fn + ['']
    if '--w' in sys.argv:   # row 785: the W4-W6 twin, written beside the verbatim file, never over it
        text = '\n'.join(out)
        for old, new in W:
            if text.count(old) != 1:
                sys.exit(f'REFUSED: a W anchor read {text.count(old)} times: {old!r}')
            text = text.replace(old, new)
        text = text.replace(' * copied verbatim from the c-ares headers at the same tag (the script names each blob). Deviations: W1, W2. */',
                            ' * copied verbatim from the c-ares headers at the same tag (the script names each blob). Deviations: W1, W2,\n'
                            ' * and W4-W6 (libc calls as the loops T reads; extract_cares_whole.py --w names each). */')
        path = os.path.join(d, 'cares_create_query_w.c')
        with open(path, 'x', encoding='utf-8') as f:
            f.write(text)
        print(f'wrote {path}: W4-W6 applied, each anchor read once')
        return 0
    path = os.path.join(d, 'cares_create_query_whole.c')
    with open(path, 'x', encoding='utf-8') as f:
        f.write('\n'.join(out))
    print(f'wrote {path}: {len(out)} lines, the function {len(fn)} lines')
    return 0


# row 785 (PRICE-CARES-WHOLE G8, the design fork's arm (ii)): each libc call the whole function makes, as the loop or compare
# T already reads, so T need not model calls. Each is checked natively against the verbatim build on the oracle's names.
W = [
    ('  len = strlen(name) + 2 + HFIXEDSZ + QFIXEDSZ +\n',
     '  for (len = 0; name[len]; len++)   /* W4: strlen(name) */\n    ;\n  len = len + 2 + HFIXEDSZ + QFIXEDSZ +\n'),
    ('  if (strcmp(name, ".") == 0)\n',
     "  if (name[0] == '.' && name[1] == '\\0')   /* W5: strcmp(name, \".\") == 0 */\n"),
    ('  memset(q, 0, HFIXEDSZ);\n',
     '  for (size_t w6 = 0; w6 < HFIXEDSZ; w6++)   /* W6: memset(q, 0, HFIXEDSZ) */\n    q[w6] = 0;\n'),
    ('      memset(q, 0, EDNSFIXEDSZ);\n',
     '      for (size_t w6 = 0; w6 < EDNSFIXEDSZ; w6++)   /* W6: memset(q, 0, EDNSFIXEDSZ) */\n        q[w6] = 0;\n'),
]


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
