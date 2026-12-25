/* row 836 POST-PIN (disclosed in RESULTS-T-DNRULES, DR4): ip.c with its loop's ternary stored before the add, so no SSA value
 * lives across the ternary's blocks. ip.c's third phi adds a's load, made in the block BEFORE the ternary, to the phi: an SSA
 * value live across blocks, a fourth construct (row 837), which is musl v1.1.2's own shape (dest's load before the clamp). */
int ip(int s, int t)
{
	int d = s > 254 ? 254 : s;
	int e = t < 0 ? -t : t + d;
	int i, x, a = 0;
	for (i = 0; i < 3; i++) {
		x = i == 1 ? e : d;
		a = a + x;
	}
	return a;
}
