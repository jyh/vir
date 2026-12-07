/* row 836 (PREDICTIONS-T-DNRULES): rule B2's refusal fixture. Pointer equality ACROSS two regions (two pointer parameters):
 * T reads each parameter as its own object, so B2 refuses it, as T refuses a difference across two (C5). */
int pe2(const unsigned char *a, const unsigned char *b)
{
	if (a == b)
		return 1;
	return 0;
}
