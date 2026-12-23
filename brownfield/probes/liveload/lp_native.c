/* row 837 POST-PIN (RESULTS-T-LIVELOAD LL6): the NATIVE oracle for A36's lp rows, built with lp.c under ASan + signed-overflow
 * UBSan (-O0, no recovery). usage: lp_native HEX S   lp(m, S) on a heap block m of EXACTLY the HEX bytes. Prints `RET r`. */
#include <stdio.h>
#include <stdlib.h>

int lp(const unsigned char *b, int s);

int main(int argc, char **argv)
{
	unsigned char *m;
	const char *h;
	char *e;
	long n = 1, i;

	if (argc != 3 || !*argv[1])
		return 2;
	for (h = argv[1]; *h; h++)
		n += *h == ',';
	m = malloc(n);
	for (i = 0, h = argv[1]; i < n; i++) {
		m[i] = (unsigned char)strtoul(h, &e, 16);
		h = *e ? e + 1 : e;
	}
	printf("RET %d\n", lp(m, atoi(argv[2])));
	free(m);
	return 0;
}
