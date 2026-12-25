/* row 817 (PREDICTIONS-T-RETHEAP): a function that returns a pointer into a heap block it allocated, or NULL (sudo set_cmnd's
 * `return user_args;` / `return NULL;`, through clang's retval slot). C: NULL when n <= 0, else b + k for b = malloc(n) with
 * b[i] = i + 10. It never frees. */
#include <stdlib.h>

char *rh(long n, int k)
{
	char *b;
	long i;

	if (n <= 0 || (b = malloc(n)) == NULL)
		return NULL;
	for (i = 0; i < n; i++)
		b[i] = (char)(i + 10);
	return b + k;
}
