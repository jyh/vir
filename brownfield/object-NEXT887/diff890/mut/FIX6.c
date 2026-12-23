/* MUTANT (row 890), NOT AN OBJECT OF RECORD: S6 with musl v1.1.8's two hunks */
/* STAND-IN, NOT AN OBJECT OF RECORD (row 887): musl_inet_pton_v117 with S1..S6; S6: S6 the recursive IPv4-tail call dropped (need_v4 returns 1 unparsed: a MEASUREMENT stand-in only) */
#include <sys/socket.h>
#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <string.h>


int inet_pton(int af, const char *restrict s, void *restrict a0)
{
	uint16_t ip[8];
	unsigned char *a = a0;
	int i, j, v, d=0, brk=-1, need_v4=0;

	if (af==AF_INET) {
		for (i=0; i<4; i++) {
			for (v=j=0; j<3 && ((unsigned)(s[j])-'0') < 10; j++)
				v = 10*v + s[j]-'0';
			if (j==0 || (j>1 && s[0]=='0') || v>255) return 0;
			a[i] = v;
			if (s[j]==0 && i==3) return 1;
			if (s[j]!='.') return 0;
			s += j+1;
		}
		return 0;
	} else if (af!=AF_INET6) {
		return -1;
	}

	if (*s==':' && *++s!=':') return 0;

	for (i=0; ; i++) {
		if (s[0]==':' && brk<0) {
			brk=i;
			ip[i&7]=0;
			if (!*++s) break;
			if (i==7) return 0;
			continue;
		}
		for (v=j=0; j<4 && (d=(((unsigned)s[j]-'0'<10) ? (int)((unsigned)s[j]-'0') : ((((unsigned)s[j]|32)-'a'<6) ? (int)(((unsigned)s[j]|32)-'a'+10) : -1)))>=0; j++)
			v=16*v+d;
		if (j==0) return 0;
		ip[i&7] = v;
		if (!s[j] && (brk>=0 || i==7)) break;
		if (i==7) return 0;
		if (s[j]!=':') {
			if (s[j]!='.' || (i<6 && brk<0)) return 0;
			need_v4=1;
			i++;
			break;
		}
		s += j+1;
	}
	if (brk>=0) {
		for (j=i-brk; j>=0; j--) ip[brk+7-i+j] = ip[brk+j];
		for (j=0; j<7-i; j++) ip[brk+j] = 0;
	}
	for (j=0; j<8; j++) {
		*a++ = ip[j]>>8;
		*a++ = ip[j];
	}
	return 1;
}
