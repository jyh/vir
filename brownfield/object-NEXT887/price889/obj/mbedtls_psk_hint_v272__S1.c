/* STAND-IN, NOT AN OBJECT OF RECORD (row 889): mbedtls_psk_hint_v272 with S1..S1; S1: S1 the cursor as a buffer + an index cell (G4, G5 removed); end still a pointer */
/* STATUS-vir row 887 survey object. Source: mbedTLS mbedtls-2.7.2 library/ssl_cli.c :2048-2086. Cuts: static dropped. */
#include <stddef.h>   /* size_t */
typedef struct mbedtls_ssl_context mbedtls_ssl_context;   /* incomplete: the function only casts it to void */
#define MBEDTLS_ERR_SSL_FEATURE_UNAVAILABLE               -0x7080   /* include/mbedtls/ssl.h :62 at the tag */
#define MBEDTLS_ERR_SSL_BAD_HS_SERVER_KEY_EXCHANGE        -0x7B00   /* include/mbedtls/ssl.h :83 */
#define MBEDTLS_SSL_DEBUG_MSG( level, args )            do { } while( 0 )   /* debug.h :70, MBEDTLS_DEBUG_C off */

int ssl_parse_server_psk_hint( mbedtls_ssl_context *ssl,
                                      unsigned char *buf, long *pi,
                                      unsigned char *end )
{
    int ret = MBEDTLS_ERR_SSL_FEATURE_UNAVAILABLE;
    size_t  len;
    ((void) ssl);

    /*
     * PSK parameters:
     *
     * opaque psk_identity_hint<0..2^16-1>;
     */
    if( buf + *pi > end - 2 )
    {
        MBEDTLS_SSL_DEBUG_MSG( 1, ( "bad server key exchange message "
                                    "(psk_identity_hint length)" ) );
        return( MBEDTLS_ERR_SSL_BAD_HS_SERVER_KEY_EXCHANGE );
    }
    len = buf[*pi] << 8 | buf[*pi + 1];
    *pi += 2;

    if( buf + *pi > end - len )
    {
        MBEDTLS_SSL_DEBUG_MSG( 1, ( "bad server key exchange message "
                                    "(psk_identity_hint length)" ) );
        return( MBEDTLS_ERR_SSL_BAD_HS_SERVER_KEY_EXCHANGE );
    }

    /*
     * Note: we currently ignore the PKS identity hint, as we only allow one
     * PSK to be provisionned on the client. This could be changed later if
     * someone needs that feature.
     */
    *pi += (long)len;
    ret = 0;

    return( ret );
}
