/* row 910 (PREDICTIONS-T-VOIDNOT): one function for T's two opt-in rules. It is void (`ret void`, voidret), and its `!` is an
 * OPERAND of `&&` in a loop test, cJSON_Minify v1.7.10's form (`while (*json && !((*json == '*') && (json[1] == '/')))`), which
 * clang -O0 writes as `xor i1 …, true` (boolnot, outside layer mode); a `!` in an `if` is folded into the branch instead.
 * cJSON's memory shape: a write pointer trailing a read pointer in ONE caller region, rewritten in place.
 * Each 'c' drops itself and what follows it up to the next "ab" (kept) or the end. */
void vn(char *s)
{
	char *w = s;

	if (!*s)
		return;
	while (*s) {
		if (*s == 'c') {
			while (*s && !((*s == 'a') && (s[1] == 'b')))
				s++;
			if (!*s)
				break;
		}
		*w++ = *s++;
	}
	*w = '\0';
}
