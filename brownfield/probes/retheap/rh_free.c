/* row 817 (PREDICTIONS-T-RETHEAP): the case --ret-heap must REFUSE: the block is freed, then returned (a dangling pointer).
 * --heap-cap drops `free`, so T cannot see the use after it; the rule refuses any function that frees. */
#include <stdlib.h>

char *rh_free(long n)
{
	char *b = malloc(4);

	b[0] = 1;
	if (n > 0)
		free(b);
	return b;
}
