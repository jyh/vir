/* STATUS-vir row 871 (PREDICTIONS-ORACLE-SUDO-W): w_native.c's harness (row 818, unchanged beside it) for MANY cases in one
 * process, the FIXED W twin only (unescape_fixed_w.c, SUDO_1_9_5p2).
 * stdin: lines "S1 S2 AV": S1, S2 the two strings' bytes in hex, comma-separated, each in a heap block of EXACTLY that many
 * bytes (no NUL added); AV NewArgv as tags, comma-separated (0 NULL, j S_j), a block of exactly that many pointers.
 * stdout per line: NULL, or `STR h,h,...`, the returned buffer's bytes up to and including its first NUL, in hex. A fault is
 * ASan's report on stderr (it ends the process). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

int main(void)
{
	static char a1[4096], a2[4096], a3[4096];
	while (scanf("%4095s %4095s %4095s", a1, a2, a3) == 3) {
		char *s[3], **av, *end, *r;
		const char *t = a3;
		size_t n = count(a3), i;
		s[0] = NULL;
		s[1] = bytes(a1);
		s[2] = bytes(a2);
		av = malloc(n * sizeof(char *));
		for (i = 0; i < n; i++) {
			long j = strtol(t, &end, 10);
			if (j < 0 || j > 2)
				return 2;
			av[i] = s[j];
			t = end + 1;
		}
		r = unescape_args_fixed(av);
		if (r == NULL) {
			printf("NULL\n");
		} else {
			printf("STR ");
			for (i = 0;; i++) {
				printf(i ? ",%02x" : "%02x", (unsigned char)r[i]);
				if (r[i] == '\0')
					break;
			}
			printf("\n");
		}
		free(r);
		free(av);
		free(s[1]);
		free(s[2]);
	}
	return 0;
}
