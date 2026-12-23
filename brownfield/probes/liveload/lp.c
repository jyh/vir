/* row 837 POST-PIN (RESULTS-T-LIVELOAD LL6): B4's POINTER branch, which A36's ip.c never produced. p moves (p + 1), then
 * `*(p + clamp)` loads p BEFORE the clamp's ternary and forms the address after its merge: a ptr slot's load live across blocks
 * at a NONZERO offset (musl v1.1.2's dest is the same shape at offset 0, where no offset mutant can show). */
int lp(const unsigned char *b, int s)
{
	const unsigned char *p = b;
	p = p + 1;
	return *(p + (s > 2 ? 2 : s));
}
