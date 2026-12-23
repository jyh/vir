/* row 816 (PREDICTIONS-T-INTAG): sudo set_cmnd's walk over a NULL-terminated pointer array, with an inner walk of each
 * string (the shape of D7's loop): av moves over the array, `from = *av` loads a pointer from data, `*from` reads through it,
 * `from++` moves it. C: the total length of the strings av[0], av[1], ... before the first NULL. */
long it_walk(char **av)
{
	long n = 0;
	char *from;

	for (; (from = *av); av++)
		while (*from) {
			n++;
			from++;
		}
	return n;
}
