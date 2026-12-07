/* row 887: drive one extracted cJSON_Minify on argv[1], copied into a heap buffer of EXACTLY strlen+1 bytes. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void cJSON_Minify(char *json);
int main(int argc, char **argv)
{
    size_t n = strlen(argv[1]) + 1;
    char *b = malloc(n);
    memcpy(b, argv[1], n);
    cJSON_Minify(b);
    printf("OUT[%s]\n", b);
    free(b);
    return 0;
}
