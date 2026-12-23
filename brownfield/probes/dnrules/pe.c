/* row 836 (PREDICTIONS-T-DNRULES): rule B2's fixture. Pointer equality within ONE region: `p != e` (icmp ne ptr) and
 * `p == b + k` (icmp eq ptr, true iff the loop never ran). No second pointer parameter and no integer phi. */
int pe(const unsigned char *b, int n, int k)
{
	const unsigned char *p = b + k, *e = b + n;
	int c = 0;
	while (p != e) {
		c = c + *p;
		p = p + 1;
	}
	if (p == b + k)
		c = c + 1000;
	return c;
}
