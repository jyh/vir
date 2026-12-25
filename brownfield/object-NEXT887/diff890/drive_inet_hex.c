/* STATUS-vir row 890: the native driver for musl inet_pton (v1.1.7 or the stand-in S6, linked beside it).
 * usage: drive_inet_hex AF HEX|- LAYOUT A0LEN
 *   HEX is s's bytes (no NUL), '-' for the empty string. A0LEN is a0's size in bytes. LAYOUT places the two in the heap:
 *     two  s in a block of exactly n = len + 1 bytes, a0 in its own block of exactly A0LEN bytes
 *     sa   ONE block of n + A0LEN bytes: s at offset 0, a0 at offset n          (T's --one-region s:a0)
 *     as   ONE block of A0LEN + n bytes: a0 at offset 0, s at offset A0LEN      (T's --one-region a0:s)
 *   Every a0 byte is 0xAA before the call. Prints `OK <ret> <hex of a0's A0LEN bytes>` and exits 0; an ASan report exits
 *   non-zero and the runner reads it. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int inet_pton(int af, const char *restrict s, void *restrict a0);

static int hexv(int c) { return c <= '9' ? c - '0' : (c | 32) - 'a' + 10; }

int main(int argc, char **argv)
{
	if (argc != 5) return 2;
	int af = atoi(argv[1]);
	const char *h = argv[2];
	size_t len = strcmp(h, "-") == 0 ? 0 : strlen(h) / 2, n = len + 1, a0len = (size_t)atoi(argv[4]);
	char *s;
	unsigned char *a0;
	if (strcmp(argv[3], "two") == 0) {
		s = malloc(n);
		a0 = malloc(a0len);
	} else if (strcmp(argv[3], "sa") == 0) {
		s = malloc(n + a0len);
		a0 = (unsigned char *)s + n;
	} else if (strcmp(argv[3], "as") == 0) {
		a0 = malloc(a0len + n);
		s = (char *)a0 + a0len;
	} else {
		return 2;
	}
	for (size_t i = 0; i < len; i++) s[i] = (char)(hexv(h[2 * i]) * 16 + hexv(h[2 * i + 1]));
	s[len] = 0;
	memset(a0, 0xAA, a0len);
	int r = inet_pton(af, s, a0);
	printf("OK %d ", r);
	for (size_t i = 0; i < a0len; i++) printf("%02x", a0[i]);
	printf("\n");
	return 0;
}
