#include <stdlib.h>
#include <stdio.h>

/* Row 775's positive control: a planted one-byte heap overflow that ASan must report (WRITE of size 1, 0 bytes past a 4-byte block). */
int main(int argc, char **argv) {
  (void)argv;
  char *p = malloc(4);
  p[4 + (argc - 1)] = 'x';
  printf("not reached under ASan: %c\n", p[0]);
  free(p);
  return 0;
}
