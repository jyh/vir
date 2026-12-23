/* row 818 (PREDICTIONS-SUDO-W-DIFF): the NATIVE side of the differential, built with both W twins under ASan (-O0).
 * usage: w_native REL S1 S2 AV
 *   REL  p1 (unescape_w.c, SUDO_1_9_5p1) | p2 (unescape_fixed_w.c, SUDO_1_9_5p2)
 *   S1, S2  the two strings' bytes in hex, comma-separated, each in a heap block of EXACTLY that many bytes (no NUL added)
 *   AV  NewArgv as tags, comma-separated: 0 is NULL, j is S_j; a block of exactly that many pointers (no NULL added).
 *       NewArgv[0] is never read by the function; a case gives it as 0.
 * Prints NULL, or `STR h,h,...`: the returned buffer's bytes up to and including its first NUL, in hex. A fault is ASan's
 * report on stderr. A tag past 2 is refused (rc 2). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

char *unescape_args(char **NewArgv);
char *unescape_args_fixed(char **NewArgv);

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
	char *s[3], **av, *end, *r;
	const char *t;
	size_t n, i;

	if (argc != 5)
		return 2;
	s[0] = NULL;
	s[1] = bytes(argv[2]);
	s[2] = bytes(argv[3]);
	t = argv[4];
	n = count(t);
	av = malloc(n * sizeof(char *));
	for (i = 0; i < n; i++) {
		long j = strtol(t, &end, 10);

		if (j < 0 || j > 2)
			return 2;
		av[i] = s[j];
		t = end + 1;
	}
	r = strcmp(argv[1], "p1") == 0 ? unescape_args(av) : unescape_args_fixed(av);
	if (r == NULL) {
		printf("NULL\n");
		return 0;
	}
	printf("STR ");
	for (i = 0;; i++) {
		printf(i ? ",%02x" : "%02x", (unsigned char)r[i]);
		if (r[i] == '\0')
			break;
	}
	printf("\n");
	return 0;
}
