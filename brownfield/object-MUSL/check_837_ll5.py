"""row 837 (PREDICTIONS-T-LIVELOAD LL5): in mode {layer, nodefault, capvar} with oneregion/ptreq/intphi, (1) v1.1.2's binding
under liveload; (2) v1.1.1's term, info and Lean text with vs without liveload. usage (from brownfield/):
python3 -I object-MUSL/check_837_ll5.py tools/llvm2s1.py"""
import hashlib
import importlib.util
import sys

spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)
kw = dict(layer=True, nodefault=True, capvar=True, oneregion='base:end,src', ptreq=True, intphi=True)
v2 = open('object-MUSL/dn_expand_fixed.O0.ll').read()
p, i, _ = T.translate(v2, liveload=True, **kw)
print('v1.1.2 liveload bindings: %r' % (i.get('liveload'),))
lt = T.lean_file(p, i, 'tl_dn2')
print('v1.1.2 Lean text: %d bytes, sha256/16 %s' % (len(lt.encode()), hashlib.sha256(lt.encode()).hexdigest()[:16]))
v1 = open('object-MUSL/dn_expand.O0.ll').read()
outs = []
for ll in (False, True):
    p, i, t = T.translate(v1, liveload=ll, **kw)
    outs.append((repr(p), repr(i), repr(t), T.lean_file(p, i, 'tl_dn1')))
print('v1.1.1 with vs without liveload: term %s, info %s, table %s, Lean text %s' % tuple(
    'EQUAL' if a == b else 'DIFFERS' for a, b in zip(outs[0], outs[1])))
print('v1.1.1 Lean text: %d bytes, sha256/16 %s' % (len(outs[0][3].encode()), hashlib.sha256(outs[0][3].encode()).hexdigest()[:16]))
