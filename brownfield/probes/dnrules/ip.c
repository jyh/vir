/* row 836 (PREDICTIONS-T-DNRULES): rule B3's fixture. Integer phis (clang -O0's merge of a ternary): a constant and a loaded
 * value (the clamp of musl's fix, `space > 254 ? 254 : space`), two computed values, and one inside a loop. */
int ip(int s, int t)
{
	int d = s > 254 ? 254 : s;
	int e = t < 0 ? -t : t + d;
	int i, a = 0;
	for (i = 0; i < 3; i++)
		a = a + (i == 1 ? e : d);
	return a;
}
