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

/* Extracted by extract.py (STATUS-vir row 541) from sudoers.c at SUDO_1_9_5p2 (blob 20f760bc6ef2e41c31634b65ecc83ea15142b8c6): set_cmnd's
 * "set user_args" block, shell mode, lines 958-963 and 971-991 verbatim except D1-D3, D4 and D7 (see extract.py --w). */
#define isspace(c) ((c) == ' ' || ((c) >= '\t' && (c) <= '\r'))   /* D4: the C locale's isspace */
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

char *
unescape_args_fixed(char **NewArgv)
{
	    char *to, *from, **av;
	    size_t size;
	    char *user_args;

	    for (size = 0, av = NewArgv + 1; *av; av++)
		{ size_t d7 = 0; while ((*av)[d7]) d7++; size += d7 + 1; }   /* D7: strlen(*av) */
	    if (size == 0 || (user_args = malloc(size)) == NULL) {
		return NULL;
	    }
		for (to = user_args, av = NewArgv + 1; (from = *av); av++) {
		    while (*from) {
			if (from[0] == '\\' && from[1] != '\0' &&
				!isspace((unsigned char)from[1])) {
			    from++;
			}
			if (size - (to - user_args) < 1) {
			    return NULL;
			}
			*to++ = *from++;
		    }
		    if (size - (to - user_args) < 1) {
			return NULL;
		    }
		    *to++ = ' ';
		}
		*--to = '\0';
	    return user_args;
}
