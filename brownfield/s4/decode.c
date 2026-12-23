/* decode.c: decode a code image with Intel XED and print each instruction's fields, never XED's text (S4).
   usage: decode IMAGE.bin START(decimal)
   line: address TAB length TAB iclass TAB operand TAB operand ...
     r:REG    a register (its largest enclosing register, with /8 for a byte register, /32 for a 32-bit one)
     m:WIDTHBYTES:BASE:INDEX:SCALE:DISP[:SEGPREFIX][:LOCK]
     i:VALUE  an immediate, sign-extended to 64 bits as the operation uses it
     d:VALUE  a branch displacement
   build: cc -I$XED/include decode.c $XED/lib/libxed.a -o decode */
#include <stdio.h>
#include <stdlib.h>
#include <xed/xed-interface.h>

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  FILE *f = fopen(argv[1], "rb");
  if (!f) return 2;
  static unsigned char b[1 << 24];
  size_t n = fread(b, 1, sizeof b, f), o = 0;
  unsigned long long start = strtoull(argv[2], 0, 10);
  xed_tables_init();
  while (o < n) {
    xed_decoded_inst_t x;
    xed_decoded_inst_zero(&x);
    xed_decoded_inst_set_mode(&x, XED_MACHINE_MODE_LONG_64, XED_ADDRESS_WIDTH_64b);
    xed_error_enum_t e = xed_decode(&x, b + o, n - o > 15 ? 15 : (unsigned)(n - o));
    if (e != XED_ERROR_NONE) { printf("%llu\tERROR\t%s\n", start + o, xed_error_enum_t2str(e)); return 1; }
    unsigned len = xed_decoded_inst_get_length(&x);
    printf("%llu\t%u\t%s", start + o, len, xed_iclass_enum_t2str(xed_decoded_inst_get_iclass(&x)));
    const xed_inst_t *xi = xed_decoded_inst_inst(&x);
    for (unsigned i = 0; i < xed_inst_noperands(xi); i++) {
      const xed_operand_t *op = xed_inst_operand(xi, i);
      /* the count of a shift is implicit in the form `by cl` and in the form `by 1`: without it the two look the same (not in master's s4/decode.c) */
      int shr = xed_decoded_inst_get_iclass(&x) == XED_ICLASS_SHR && xed_operand_operand_visibility(op) == XED_OPVIS_IMPLICIT;
      if (xed_operand_operand_visibility(op) != XED_OPVIS_EXPLICIT && !shr) continue;
      xed_operand_enum_t k = xed_operand_name(op);
      if (xed_operand_is_register(k)) {
        xed_reg_enum_t r = xed_decoded_inst_get_reg(&x, k);
        printf("\tr:%s", xed_reg_enum_t2str(xed_get_largest_enclosing_register(r)));
        if (xed_get_register_width_bits64(r) != 64) printf("/%u", xed_get_register_width_bits64(r));
        if (r >= XED_REG_AH && r <= XED_REG_BH) printf("/HIGH");
      } else if (k == XED_OPERAND_MEM0 || k == XED_OPERAND_AGEN) {
        printf("\tm:%u:%s:%s:%u:%lld", k == XED_OPERAND_AGEN ? 0 : xed_decoded_inst_get_memory_operand_length(&x, 0),
               xed_reg_enum_t2str(xed_decoded_inst_get_base_reg(&x, 0)), xed_reg_enum_t2str(xed_decoded_inst_get_index_reg(&x, 0)),
               xed_decoded_inst_get_scale(&x, 0), (long long)xed_decoded_inst_get_memory_displacement(&x, 0));
        if (xed_operand_values_has_segment_prefix(xed_decoded_inst_operands_const(&x))) printf(":SEG");
        if (xed_operand_values_has_lock_prefix(xed_decoded_inst_operands_const(&x))) printf(":LOCK");
      } else if (k == XED_OPERAND_IMM0) {
        if (xed_decoded_inst_get_immediate_width_bits(&x) == 64)
          printf("\ti:%lld", (long long)xed_decoded_inst_get_unsigned_immediate(&x));
        else
          printf("\ti:%lld", (long long)xed_decoded_inst_get_signed_immediate(&x));
      } else if (k == XED_OPERAND_RELBR) {
        printf("\td:%lld", (long long)xed_decoded_inst_get_branch_displacement(&x));
      } else printf("\t?:%s", xed_operand_enum_t2str(k));
    }
    printf("\n");
    o += len;
  }
  fprintf(stderr, "decoded to offset %zu of %zu\n", o, n);
  return 0;
}
