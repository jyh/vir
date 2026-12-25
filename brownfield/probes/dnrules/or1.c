/* row 836 (PREDICTIONS-T-DNRULES): rule B1's fixture. base, end and src point into ONE caller object, as musl __dn_expand's
 * three do. p starts at src and jumps back into base: without --one-region T gives each pointer parameter its own region, and
 * the slot p holds two. No pointer equality and no integer phi here, so the arm reads B1 alone. */
int or1(const unsigned char *base, const unsigned char *end, const unsigned char *src)
{
	const unsigned char *p = src;
	int s = 0, n = 0;
	while (end - p > 0 && n < 8) {
		int c = *p;
		s = s * 3 + c;
		if (c >= 128 && c - 128 < end - base)
			p = base + (c - 128);
		else if (c >= 128)
			return -1;
		else
			p = p + 1;
		n = n + 1;
	}
	return s;
}
