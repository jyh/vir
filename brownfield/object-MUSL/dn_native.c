/* row 835: the NATIVE side of the dn_expand census, built under ASan (-O0) with both versions, each renamed at compile time
 * (dn_expand.c as dn_v1, v1.1.1 under D1; dn_expand_fixed.c as dn_v2, v1.1.2 under D1).
 * usage: dn_native REL MSG SRC SPACE
 *   REL    v1 | v2
 *   MSG    the DNS message's bytes in hex, comma-separated, in a heap block of EXACTLY that many bytes (base .. end)
 *   SRC    the name's offset in MSG (0 <= SRC <= length; SRC == length is p == end)
 *   SPACE  the caller's `space`; dest is a heap block of EXACTLY max(SPACE, 0) bytes, filled with 0xAA first. A block of
 *          0 bytes is allocated as 1 byte and POISONED, since a 0-byte block has one readable byte under ASan here.
 * Prints `RET r DEST h,h,...` (dest's bytes after the call, all of them). A fault is ASan's report on stderr; a hang is the
 * runner's timeout. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sanitizer/asan_interface.h>

int dn_v1(const unsigned char *base, const unsigned char *end, const unsigned char *src, char *dest, int space);
int dn_v2(const unsigned char *base, const unsigned char *end, const unsigned char *src, char *dest, int space);

int main(int argc, char **argv)
{
	size_t n = 0, i, cap;
	const char *h;
	unsigned char *msg;
	char *dest, *e;
	long src, space;
	int r;

	if (argc != 5 || (strcmp(argv[1], "v1") && strcmp(argv[1], "v2")))
		return 2;
	if (*argv[2])
		for (n = 1, h = argv[2]; *h; h++)
			n += *h == ',';
	msg = malloc(n ? n : 1);                       /* MSG block */
	for (i = 0, h = argv[2]; i < n; i++) {
		msg[i] = (unsigned char)strtoul(h, &e, 16);
		h = *e ? e + 1 : e;
	}
	if (!n)
		__asan_poison_memory_region(msg, 1);
	src = strtol(argv[3], NULL, 10);
	space = strtol(argv[4], NULL, 10);
	if (src < 0 || (size_t)src > n)
		return 2;
	cap = space > 0 ? (size_t)space : 0;
	dest = malloc(cap ? cap : 1);                  /* DEST block */
	memset(dest, 0xAA, cap ? cap : 1);
	if (!cap)
		__asan_poison_memory_region(dest, 1);
	r = (argv[1][1] == '1' ? dn_v1 : dn_v2)(msg, msg + n, msg + src, dest, (int)space);
	printf("RET %d DEST ", r);
	for (i = 0; i < cap; i++)
		printf("%s%02x", i ? "," : "", (unsigned char)dest[i]);
	printf("\n");
	return 0;
}
