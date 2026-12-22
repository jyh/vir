/* sudo_own_header.c: row 1106 (RESULTS-SUDO-HARM): the unescape loop of sudo 1.9.5p1 with sudo's OWN header (the text of object-SUDO/sudoers.c.SUDO_1_9_5p1.upstream; CVE-2021-3156, fixed since January 2021)
 * on the arguments `\` and `a`, with `bc` right behind them. Both strings lie in one arena each, so no access leaves the memory that is there.
 * cc -O0 -Wall attempts/sudo_own_header.c -o WORK/own && WORK/own      prints: 0 97 32 97 0 119 119 119      (119 is the filling, 0x77) */
#include <ctype.h>
#include <stdio.h>
#include <string.h>
int main(void) {
    static char from_[16] = { '\\', 0, 'a', 0, 'b', 'c', 0 }; static char out[16]; memset(out, 0x77, sizeof out);
    char *argv_[] = { from_, from_ + 2, NULL }, **av, *to, *from;
    for (to = out, av = argv_; (from = *av); av++) {
        while (*from) {
            if (from[0] == '\\' && !isspace((unsigned char)from[1]))
                from++;
            *to++ = *from++;
        }
        *to++ = ' ';
    }
    *--to = '\0';
    for (int i = 0; i < 8; i++) printf("%d ", (unsigned char)out[i]);
    printf("\n"); return 0;
}
