"""STATUS-vir row 887: extract each candidate function from its upstream file, verbatim but for NAMED cuts, each of which must
match exactly once. A function's span runs from its header line to the first later line that is exactly `}`.
usage: python3 -I extract_887.py <upstream dir> <out dir>
Prelude lines are declarations and macro values READ from the tag's own headers (the source line is named beside each)."""
import hashlib
import os
import subprocess
import sys

U, OUT = sys.argv[1], sys.argv[2]
BLOBS = {   # git hash-object of each kept upstream file, as `git rev-parse <tag>:<path>` printed it at the clone
    'cJSON.c.v1.7.10': '74df6ec7a1d0b44f4c8b2849cdae9dcd4c6fd2a5',
    'cJSON.c.v1.7.11': 'b0bc3e874e8c9da7b5c529963f3e5263c88721d7',
    'ssl_cli.c.mbedtls-2.7.0': '2534346a49f6fbe0c309c11b664da3fa617e34ea',
    'ssl_cli.c.mbedtls-2.7.2': '786d049ec8c07bf444afa3932b46b3ff8cea2791',
    'inet_net_pton.c.cares-1_19_0': '840de5065290f64fee234890cf89f42e447447a1',
}


def blob_ok(name):
    h = subprocess.run(['git', 'hash-object', os.path.join(U, name)], capture_output=True, text=True, check=True).stdout.strip()
    if h != BLOBS[name]:
        sys.exit(f'REFUSED: {name} hashes {h}, not {BLOBS[name]}')
    return open(os.path.join(U, name), encoding='utf-8').read().split('\n')


def span(lines, header):
    """lines[i:j+1] where lines[i] starts with `header` (exactly one such line) and j is the first later line == '}'."""
    hits = [i for i, ln in enumerate(lines) if ln.startswith(header)]
    if len(hits) != 1:
        sys.exit(f'REFUSED: header {header!r} found {len(hits)} times')
    i = hits[0]
    j = next(k for k in range(i, len(lines)) if lines[k] == '}')
    return i, j


def cut(text, old, new, why):
    if text.count(old) != 1:
        sys.exit(f'REFUSED: cut {why!r} matches {text.count(old)} times')
    return text.replace(old, new)


def emit(name, prelude, body, src, cuts):
    p = os.path.join(OUT, name + '.c')
    head = [f'/* STATUS-vir row 887 survey object. Source: {src}. Cuts: {"; ".join(cuts) if cuts else "none"}. */']
    with open(p, 'w', encoding='utf-8') as f:
        f.write('\n'.join(head + prelude + [''] + [body, '']))
    print(f'{name}.c sha256/16 {hashlib.sha256(open(p, "rb").read()).hexdigest()[:16]} lines {len(body.split(chr(10)))} '
          f'(function span) cuts {len(cuts)}')


os.makedirs(OUT, exist_ok=True)
# 1. cJSON cJSON_Minify (MIT). v1.7.10 vulnerable (CVE-2019-11834, -11835); v1.7.11 fixed (three static helpers + the function).
L = blob_ok('cJSON.c.v1.7.10')
i, j = span(L, 'CJSON_PUBLIC(void) cJSON_Minify(char *json)')
b = cut('\n'.join(L[i:j + 1]), 'CJSON_PUBLIC(void) cJSON_Minify', 'void cJSON_Minify', 'CJSON_PUBLIC (visibility macro) dropped')
emit('cjson_minify_v1710', ['#include <stddef.h>   /* NULL */'], b, f'cJSON v1.7.10 cJSON.c :{i + 1}-{j + 1}',
     ['CJSON_PUBLIC(void) -> void'])
L = blob_ok('cJSON.c.v1.7.11')
i0, _ = span(L, 'static void skip_oneline_comment(char **input)')
_, j = span(L, 'CJSON_PUBLIC(void) cJSON_Minify(char *json)')
b = cut('\n'.join(L[i0:j + 1]), 'CJSON_PUBLIC(void) cJSON_Minify', 'void cJSON_Minify', 'CJSON_PUBLIC dropped')
sl = [ln for ln in L if ln.startswith('#define static_strlen(')]
assert len(sl) == 1
emit('cjson_minify_v1711', ['#include <stddef.h>   /* NULL */', sl[0] + '   /* cJSON.c v1.7.11 :%d */' % (L.index(sl[0]) + 1)],
     b, f'cJSON v1.7.11 cJSON.c :{i0 + 1}-{j + 1}', ['CJSON_PUBLIC(void) -> void'])
# 2. mbedTLS ssl_parse_server_psk_hint (Apache-2.0). 2.7.0 vulnerable (CVE-2018-9989); 2.7.2 fixed (one hunk).
MB = ['#include <stddef.h>   /* size_t */',
      'typedef struct mbedtls_ssl_context mbedtls_ssl_context;   /* incomplete: the function only casts it to void */',
      '#define MBEDTLS_ERR_SSL_FEATURE_UNAVAILABLE               -0x7080   /* include/mbedtls/ssl.h :62 at the tag */',
      '#define MBEDTLS_ERR_SSL_BAD_HS_SERVER_KEY_EXCHANGE        -0x7B00   /* include/mbedtls/ssl.h :83 */',
      '#define MBEDTLS_SSL_DEBUG_MSG( level, args )            do { } while( 0 )   /* debug.h :70, MBEDTLS_DEBUG_C off */']
for tag, nm in (('mbedtls-2.7.0', 'mbedtls_psk_hint_v270'), ('mbedtls-2.7.2', 'mbedtls_psk_hint_v272')):
    L = blob_ok(f'ssl_cli.c.{tag}')
    i, j = span(L, 'static int ssl_parse_server_psk_hint( mbedtls_ssl_context *ssl,')
    b = cut('\n'.join(L[i:j + 1]), 'static int ssl_parse_server_psk_hint(', 'int ssl_parse_server_psk_hint(',
            'static dropped (clang -O0 emits no unused static)')
    emit(nm, MB, b, f'mbedTLS {tag} library/ssl_cli.c :{i + 1}-{j + 1}', ['static dropped'])
# 3. c-ares inet_net_pton_ipv6 (MIT). 1.19.0 vulnerable (CVE-2023-31130); the shipped fix re-imports the file (+83 -72).
CA = ['#include <errno.h>', '#include <string.h>   /* memset, memcpy, strchr */', '#include <sys/types.h>   /* ssize_t */',
      'typedef ssize_t ares_ssize_t;   /* a STAND-IN (ares_build.h not read): a signed size type */',
      '#  define NS_IN6ADDRSZ    16   /* include/ares_nameser.h :57 at the tag */',
      '#  define NS_INT16SZ      2    /* include/ares_nameser.h :49 */',
      '#  define NS_INADDRSZ     4    /* include/ares_nameser.h :53 */',
      '#define SET_ERRNO(x)  (errno = (x))   /* src/lib/setup_once.h :441 */',
      'unsigned int aresx_sztoui(ares_ssize_t sznum);   /* src/lib/ares_nowarn.h :30 */',
      'int getbits(const char *src, int *bitsp);   /* the file\'s own static helper, declared, not extracted */',
      'int getv4(const char *src, unsigned char *dst, int *bitsp);   /* the same */']
L = blob_ok('inet_net_pton.c.cares-1_19_0')
i, j = span(L, 'inet_net_pton_ipv6(const char *src, unsigned char *dst, size_t size)')
assert L[i - 1] == 'static int'
b = '\n'.join(['int'] + L[i:j + 1])
emit('cares_inet_net_pton_ipv6_v1190', CA, b, f'c-ares cares-1_19_0 src/lib/inet_net_pton.c :{i}-{j + 1}',
     ['static dropped (the `static int` line above the header)', 'getbits/getv4 declared, not extracted'])
