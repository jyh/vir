/* row 816 (PREDICTIONS-T-INTAG): the NATIVE oracle for selftest arm A31, built with the fixtures under ASan (-O0).
 * usage: it_native FN K S1 S2 AV
 *   FN  walk | index;  K  it_index's index (ignored by walk)
 *   S1, S2  the two strings' bytes in hex, comma-separated, each in a heap block of EXACTLY that many bytes (no NUL is added)
 *   AV  the pointer array as tags, comma-separated: 0 is NULL, j is S_j; a block of exactly that many pointers (no NULL added)
 * Prints the function's result as a decimal integer. A fault is ASan's report on stderr. A tag past 2 is refused (rc 2):
 * T's closed world of K strings has no native counterpart. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

long it_walk(char **av);
int it_index(char **av, int k);

static size_t count(const char *csv)
{
	size_t n = 1;

	for (; *csv; csv++)
		n += *csv == ',';
	return n;
}

static char *bytes(const char *hex)
{
	size_t n = count(hex), i;
	char *b = malloc(n), *end;

	for (i = 0; i < n; i++) {
		b[i] = (char)strtol(hex, &end, 16);
		hex = end + 1;
	}
	return b;
}

int main(int argc, char **argv)
{
	char *s[3], **av, *end;
	const char *t;
	size_t n, i;

	if (argc != 6)
		return 2;
	s[0] = NULL;
	s[1] = bytes(argv[3]);
	s[2] = bytes(argv[4]);
	t = argv[5];
	n = count(t);
	av = malloc(n * sizeof(char *));
	for (i = 0; i < n; i++) {
		long j = strtol(t, &end, 10);

		if (j < 0 || j > 2)
			return 2;
		av[i] = s[j];
		t = end + 1;
	}
	if (strcmp(argv[1], "walk") == 0)
		printf("%ld\n", it_walk(av));
	else
		printf("%d\n", it_index(av, atoi(argv[2])));
	return 0;
}
