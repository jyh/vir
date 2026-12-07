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
            sites.append((frame.f_lineno, str(arg[1])[:120]))
    return tracer


sys.settrace(tracer)
try:
    runpy.run_path(tools + '/llvm2s1.py', run_name='__main__')
except SystemExit as e:
    code = e.code
finally:
    sys.settrace(None)
print('exit', code, 'first Reject raised at llvm2s1.py:%s' % (sites[0] if sites else None,))
