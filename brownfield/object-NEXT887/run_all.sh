#!/bin/bash
# STATUS-vir row 887 (a survey reading, no Lean): the whole measurement, from brownfield/: bash object-NEXT887/run_all.sh
# Writes obj/ (extracted objects, stand-ins, their -O0 IR) and the *.out files beside this script. T is ../tools/llvm2s1.py
# at the checkout's HEAD; the record modes are ../tools/cut_planner.py's PROGRAMS + EXTRA.
set -u
cd "$(dirname "$0")" || exit 9
python3 -I extract_887.py upstream obj > extract.out 2>&1; echo "extract rc=$?"
cp ../object-MUSL/inet_pton.c.v1.1.7.upstream obj/musl_inet_pton_v117.c   # musl's verbatim files (object-MUSL/CMD.txt)
cp ../object-MUSL/inet_pton.c.v1.1.8.upstream obj/musl_inet_pton_v118.c
python3 -I standin_887.py obj > standin.out 2>&1; echo "standin rc=$?"
bash build_887.sh obj .. > build.out 2>&1; echo "build rc=$?"
python3 -I reach_887.py .. ../object-CRC32/crc32_z.O0.ll ../object-STRLCPY/strlcpy.O0.ll ../object-MUSL/dn_expand.O0.ll \
  > reach-controls.out 2>&1; echo "reach controls rc=$?"
python3 -I reach_887.py .. obj/cjson_minify_v1710.O0.ll obj/cjson_minify_v1711.O0.ll obj/mbedtls_psk_hint_v270.O0.ll \
  obj/mbedtls_psk_hint_v272.O0.ll obj/cares_inet_net_pton_ipv6_v1190.O0.ll obj/musl_inet_pton_v117.O0.ll \
  obj/musl_inet_pton_v118.O0.ll > reach-candidates.out 2>&1; echo "reach candidates rc=$?"
python3 -I reach_887.py .. obj/cjson_minify_v1710__S1.O0.ll obj/cjson_minify_v1710__S2.O0.ll \
  obj/musl_inet_pton_v117__S1.O0.ll obj/musl_inet_pton_v117__S2.O0.ll obj/musl_inet_pton_v117__S3.O0.ll \
  obj/musl_inet_pton_v117__S4.O0.ll obj/musl_inet_pton_v117__S5.O0.ll obj/musl_inet_pton_v117__S6.O0.ll \
  > reach-standins.out 2>&1; echo "reach stand-ins rc=$?"
python3 -I calls_887.py obj/cjson_minify_v1710.O0.ll obj/cjson_minify_v1711.O0.ll obj/mbedtls_psk_hint_v270.O0.ll \
  obj/mbedtls_psk_hint_v272.O0.ll obj/cares_inet_net_pton_ipv6_v1190.O0.ll obj/musl_inet_pton_v117.O0.ll \
  obj/musl_inet_pton_v118.O0.ll > calls.out 2>&1; echo "calls rc=$?"
( cd native && bash run_minify.sh ../obj . > run_minify.out 2>&1 ); echo "native rc=$?"
