/* row 836 (PREDICTIONS-T-DNRULES): the NATIVE oracle for selftest arms A33 (or1), A34 (pe) and A35 (ip), built with the three
 * fixtures under ASan and signed-overflow UBSan (-O0, no recovery).
 * usage: dnrules_native or1 L N K HEX   or1(m, m + N, m + K) on a heap block m of EXACTLY L bytes (HEX: L comma-separated bytes)
 *        dnrules_native pe  L N K HEX   pe(m, N, K) on the same block
 *        dnrules_native ip  S T         ip(S, T)
 * 0 <= K <= N <= L is required (rc 2 otherwise): the caller's contract, which forming the pointers needs. Prints `RET r`. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int or1(const unsigned char *base, const unsigned char *end, const unsigned char *src);
int pe(const unsigned char *b, int n, int k);
int ip(int s, int t);

int main(int argc, char **argv)
{
	long l, n, k, i;
	unsigned char *m;
	const char *h;
	char *e;
	int r;

	if (argc == 4 && !strcmp(argv[1], "ip")) {
		printf("RET %d\n", ip(atoi(argv[2]), atoi(argv[3])));
		return 0;
	}
	if (argc != 6 || (strcmp(argv[1], "or1") && strcmp(argv[1], "pe")))
		return 2;
	l = atol(argv[2]);
	n = atol(argv[3]);
	k = atol(argv[4]);
	if (l < 1 || k < 0 || k > n || n > l)
		return 2;
	m = malloc(l);
	for (i = 0, h = argv[5]; i < l; i++) {
		if (!*h)
			return 2;
		m[i] = (unsigned char)strtoul(h, &e, 16);
		h = *e ? e + 1 : e;
	}
	if (*h)
		return 2;
	r = argv[1][0] == 'o' ? or1(m, m + n, m + k) : pe(m, (int)n, (int)k);
	printf("RET %d\n", r);
	free(m);
	return 0;
}
