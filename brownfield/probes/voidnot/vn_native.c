/* row 910 (PREDICTIONS-T-VOIDNOT): the NATIVE oracle for A37's vn rows, built with vn.c under ASan + signed-overflow UBSan (-O0,
 * no recovery). usage: vn_native HEX   vn(m) on a heap block m of EXACTLY the HEX bytes and a final 0 (n = bytes + 1).
 * Prints `OK h` with h the n bytes of m after the call, in hex. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void vn(char *s);

int main(int argc, char **argv)
{
	unsigned char *m;
	const char *h = argc == 2 ? argv[1] : NULL;
	long k = 0, n, i;

	if (!h)
		return 2;
	n = (long)strlen(h) / 2 + 1;
	m = malloc(n);
	for (i = 0; i + 1 < n; i++) {
		unsigned v;
		if (sscanf(h + 2 * i, "%2x", &v) != 1)
			return 2;
		m[i] = (unsigned char)v;
	}
	m[n - 1] = 0;
	vn((char *)m);
	printf("OK ");
	for (k = 0; k < n; k++)
		printf("%02x", m[k]);
	printf("\n");
	free(m);
	return 0;
}
