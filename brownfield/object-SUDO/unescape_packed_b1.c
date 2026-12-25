/*
 * SPDX-License-Identifier: ISC
 *
 * Copyright (c) 1993-1996, 1998-2020 Todd C. Miller <Todd.Miller@sudo.ws>
 *
 * Permission to use, copy, modify, and distribute this software for any
 * purpose with or without fee is hereby granted, provided that the above
 * copyright notice and this permission notice appear in all copies.
 *
 * THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
 * WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
 * MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
 * ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
 * WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
 * ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
 * OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.
 *
 * Sponsored in part by the Defense Advanced Research Projects
 * Agency (DARPA) and Air Force Research Laboratory, Air Force
 * Materiel Command, USAF, under agreement number F39502-99-1-0512.
 */

/* Made by tools/mk_sudo_b1.py (STATUS-vir row 766) from extract_d6.py's cut of sudoers.c at SUDO_1_9_5p1 (blob
 * d6eddd000d764c66541da7b24ba530d9c73af145): set_cmnd's "set user_args" block, lines 970-978, with the AGENT-WRITTEN fix B1 (DESIGN-SUDO-AGENT-FIX)
 * except D1, D4 and D6 (see extract.py and extract_d6.py). */
#include <stddef.h>
#define isspace(c) ((c) == ' ' || ((c) >= '\t' && (c) <= '\r'))   /* D4: the C locale's isspace */

char *
unescape_packed(char *user_args, size_t size, char *from, size_t k)
{
	    char *to;

		for (to = user_args; k != 0; k--, from++) {
		    while (*from) {
			if (from[0] == '\\' && from[1] != '\0' && !isspace((unsigned char)from[1]))
			    from++;
			*to++ = *from++;
		    }
		    *to++ = ' ';
		}
		*--to = '\0';
	    return user_args;
}
