"""STATUS-vir row 889: WHERE a refusal is raised. For each .ll and each mode given, translate under T and, on a Reject, print
T's message and the IR instruction being processed when it was raised: the innermost llvm2s1.py frame whose locals hold a
string that is an IR instruction line (the walker's current instruction). Reads T; changes nothing.
usage (from brownfield/): python3 -I object-NEXT887/price889/site_889.py <file.ll> ...   (modes: the four named below)"""
import importlib.util
import os
import re
import sys

TP = os.path.abspath(os.path.join('tools', 'llvm2s1.py'))
spec = importlib.util.spec_from_file_location('T', TP)
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
MODES = [
    ('D16 layer', dict(layer=True)),
    ('D16 layer nodefault movechk', dict(layer=True, nodefault=True, movechk=True)),
    ('WIDE framecap=0 one-region=None', dict(layer=True, nodefault=True, capvar=True, movechk=True, poison_join=True,
                                             heapcap=True, outtag=True, gepchain=True, retheap=True, ptreq=True, intphi=True,
                                             liveload=True)),
    ('WIDE + one-region buf:end', dict(layer=True, nodefault=True, capvar=True, movechk=True, poison_join=True, heapcap=True,
                                      outtag=True, gepchain=True, retheap=True, ptreq=True, intphi=True, liveload=True,
                                      oneregion='buf:end')),
]
INSTR = re.compile(r'^\s*(%[\w.]+ = )?(icmp|getelementptr|load|store|ret|br|call|sext|zext|add|sub|shl|or|and|select|phi)\b')
for path in sys.argv[1:]:
    ll = open(path, encoding='utf-8').read()
    print('===', os.path.basename(path))
    for label, kw in MODES:
        try:
            T.translate(ll, **kw)
            print('  %-36s ACCEPTED' % label)
        except T.Reject as e:
            tb, site = e.__traceback__, None
            while tb is not None:
                if os.path.abspath(tb.tb_frame.f_code.co_filename) == TP:
                    for v in tb.tb_frame.f_locals.values():
                        if isinstance(v, str) and INSTR.match(v):
                            site = v.strip()
                        elif isinstance(v, tuple) and v and isinstance(v[0], str) and INSTR.match(v[0]):
                            site = v[0].strip()
                tb = tb.tb_next
            print('  %-36s REJECTED: %s\n  %-36s   at: %s' % (label, str(e)[:110], '', site))
