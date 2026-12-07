"""Which `raise Reject` fired: run T on one .ll in its default mode under a trace hook; the FIRST `exception` event whose type is
named Reject, in a frame of llvm2s1.py, is the raise site. usage: python3 -I which_site.py <tools dir> <file.ll>"""
import runpy
import sys

tools, ll = sys.argv[1], sys.argv[2]
sys.path.insert(0, tools)
sys.argv = [tools + '/llvm2s1.py', ll]
sites = []


def tracer(frame, event, arg):
    if event == 'exception' and frame.f_code.co_filename.endswith('llvm2s1.py'):
        if arg[0].__name__ == 'Reject' and not sites:
            f, instr = frame, None   # row 834: the IR instruction T was translating, from the nearest frame holding one in `s`
            while f is not None and instr is None:
                v = f.f_locals.get('s')
                instr = v if isinstance(v, str) and v.lstrip().startswith(('%', 'store', 'br', 'ret', 'call')) else None
                f = f.f_back
            sites.append((frame.f_lineno, str(arg[1])[:120], instr))
    return tracer


sys.settrace(tracer)
try:
    runpy.run_path(tools + '/llvm2s1.py', run_name='__main__')
except SystemExit as e:
    code = e.code
finally:
    sys.settrace(None)
if sites:
    line, msg, instr = sites[0]
    print('exit %s; first Reject raised at llvm2s1.py:%d: %s; s-local: %s' % (code, line, msg, instr))
else:
    print('exit %s; no Reject raised' % code)
print('LIMIT: s-local is the nearest frame\'s `s` variable. It names the instruction only for a raise inside the per-instruction '
      'translation; a raise in a pass over all blocks (e.g. the slot pre-pass, :553-:583) shows that pass\'s last-read line.')
