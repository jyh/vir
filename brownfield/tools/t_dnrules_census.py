"""t_dnrules_census.py (row 836, PREDICTIONS-T-DNRULES DR5): the control t_unchanged cannot give for --ptr-eq and --int-phi
(it compares two copies with the flags OFF). Over every object*/*.ll and probes/*/*.ll (sorted), in modes {} and (layer,
nodefault, capvar):

  --predict T.py   on the UNCHANGED T: each file's first refusal and the IR instruction it was translating (a trace hook, as
                   object-MUSL/t_site.py), and the two PREDICTED sets: files refused AT an `icmp eq|ne ptr %a, %b` (two
                   non-null pointers) for ptreq, and files refused AT an `iN` phi (N > 1) for intphi
  T.py             on the NEW T: each file's outcome without vs with ptreq, and without vs with intphi; prints each file whose
                   outcome differs, then the sets, which the reader compares against --predict's

usage (from brownfield/): python3 -I tools/t_dnrules_census.py [--predict] tools/llvm2s1.py   (rc 0 always)
An outcome is ('ACC', repr(prog), repr(info)) or ('REJ', T's message), t_unchanged's form.
LIMIT: the instruction is the nearest frame's `s` local at the first Reject; a raise in a pass over all blocks (the slot
pre-pass) shows that pass's last-read line, so a pre-pass refusal never lands in a predicted set (it is not AT the construct).
"""
import glob
import importlib.util
import re
import sys

MODES = (('{}', {}), ('{layer,nodefault,capvar}', {'layer': True, 'nodefault': True, 'capvar': True}))
PTREQ = re.compile(r'^%[\w.]+ = icmp (eq|ne) ptr %[\w.]+, %[\w.]+$')
INTPHI = re.compile(r'^%[\w.]+ = phi i(8|16|32|64) ')


def load(path):
    spec = importlib.util.spec_from_file_location('T', path)
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    return T


def outcome(T, src, **kw):
    try:
        p, i, _ = T.translate(src, **kw)
        return ('ACC', repr(p), repr(i))
    except T.Reject as e:
        return ('REJ', str(e))


def site(T, src, **kw):
    """(message, instruction) of the first Reject, or None when T accepts."""
    tfile = T.__file__
    hit = []

    def tracer(frame, event, arg):
        if event == 'exception' and frame.f_code.co_filename == tfile and arg[0].__name__ == 'Reject' and not hit:
            f, instr = frame, None
            while f is not None and instr is None:
                v = f.f_locals.get('s')
                instr = v if isinstance(v, str) and v.lstrip().startswith(('%', 'store', 'br', 'ret', 'call')) else None
                f = f.f_back
            hit.append((str(arg[1]), instr))
        return tracer
    sys.settrace(tracer)
    try:
        T.translate(src, **kw)
        return None
    except T.Reject:
        return hit[0] if hit else ('?', None)
    finally:
        sys.settrace(None)


def main():
    predict = '--predict' in sys.argv
    T = load([a for a in sys.argv[1:] if a != '--predict'][0])
    files = sorted(glob.glob('object*/*.ll') + glob.glob('probes/*/*.ll'))
    for mname, kw in MODES:
        if predict:
            pe, ip = [], []
            for f in files:
                r = site(T, open(f).read(), **kw)
                if r is None:
                    continue
                msg, instr = r
                if instr and PTREQ.match(instr.strip()):
                    pe.append(f)
                if instr and INTPHI.match(instr.strip()):
                    ip.append(f)
            print('PREDICT %s ptreq (refused AT a two-pointer icmp eq|ne): %d: %s' % (mname, len(pe), ', '.join(pe) or 'none'))
            print('PREDICT %s intphi (refused AT an iN phi): %d: %s' % (mname, len(ip), ', '.join(ip) or 'none'))
            continue
        for flag in ('ptreq', 'intphi'):
            diff = []
            for f in files:
                src = open(f).read()
                a, b = outcome(T, src, **kw), outcome(T, src, **dict(kw, **{flag: True}))
                if a != b:
                    diff.append(f)
                    print('DIFFERS %s %s %s: %s -> %s' % (mname, flag, f, a[0] + (': ' + a[1][:100] if a[0] == 'REJ' else ''),
                                                         b[0] + (': ' + b[1][:100] if b[0] == 'REJ' else '')))
            print('CENSUS %s %s: files %d, differ %d: %s' % (mname, flag, len(files), len(diff), ', '.join(diff) or 'none'))


if __name__ == '__main__':
    main()
