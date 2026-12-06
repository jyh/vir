/* row 817 (PREDICTIONS-T-RETHEAP): the NATIVE oracle for selftest arm A32, built with rh.c under ASan (-O0).
 * usage: rh_native N K. Prints NULL when rh returns NULL; else `BYTE v`, the byte at the returned pointer, when K < N (the
 * fixture writes i + 10 at b[i], so v - 10 is the returned OFFSET); else `END` when K == N (one past the end: formed, not
 * read). Any other K is refused (rc 2): forming it is undefined in C, so there is no native row. */
#include <stdio.h>
#include <stdlib.h>

char *rh(long n, int k);

int main(int argc, char **argv)
{
	long n;
	int k;
	char *p;

	if (argc != 3)
		return 2;
	n = atol(argv[1]);
	k = atoi(argv[2]);
	if (n > 0 && (k < 0 || k > n))
		return 2;
	p = rh(n, k);
	if (p == NULL)
		printf("NULL\n");
	else if (k < n)
		printf("BYTE %d\n", (int)(unsigned char)p[0]);
	else
		printf("END\n");
	return 0;
}
