#!/usr/bin/env python3
"""reds_at.py WORK [ID...]: the controls AM1 to AM5 of PREDICTIONS-S4-ROUTER-AT.md, and RX1 to RX3 of PREDICTIONS-S4-ROUTER-TIME.md. Each is one
change to a copy of RouterAt.lean.
reds_at.py WORK DM [ID...]: the same for DM1 to DM5 of PREDICTIONS-S4-DEFLATE-AT.md, with DeflateAt.lean.
The copies go into one file, each in a namespace of its own, so that they need one elaboration and one turn of the build lock (K7, the
k7 project; SALTBUILD, the build wrapper). Prints, for each, the declarations that fail, and exits 1 if they are not the ones recorded
below. The copies have no `#eval` and no `#print axioms`. The unchanged file goes in too, as AM0 or DM0: it must not fail.
The file ends with the S4-KM probe, and its line is printed: it shows over which compiler the copies were made."""
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
work, K7, ids = os.path.abspath(sys.argv[1]), os.environ['K7'], sys.argv[2:]
deflate = ids[:1] == ['DM']
FILE, NS, ZERO = ('DeflateAt', 'S4D', 'DM0') if deflate else ('RouterAt', 'S4At', 'AM0')
src = open(f'{here}/{FILE}.lean', encoding='utf-8').read()
src = src[:src.index('#print axioms')]
head, body = src[:src.index(f'namespace {NS}')], src[src.index(f'namespace {NS}'):]
CLOSED = {'emit_done', 'emit_done_u', 'emit_time'}
RED = {       # the change, and the declarations that failed when the results page was written
    'AM0': ([], set()),
    'AM1': ([('280 ≤ er', '272 ≤ er')], {'env_room'}),
    'AM2': ([('0x200200000000', '0x200100000000'), ('p = 4399120252928', f'p = {0x200100000000 // 8}')], {'layS_ok'} | CLOSED),
    'AM3': ([('1 ≤ ilen o ∧ ilen o ≤ 15', '1 ≤ ilen o ∧ True')], {'bytes_k', 'bytes_u', 'bad_fault'} | CLOSED),
    'AM4': ([('S3.Returned (layS (Ck ilen) ret0 er sr (world p c)) S3.stFault',
              'S3.Returned (layS (Ck ilen) ret0 er sr (world p c)) S3.stOvf')], {'want_fault', 'bad_fault'}),
    'AM5': ([('BitVec.ofNat 64 (region + 8 * i)', 'BitVec.ofNat 64 (region + 8 * i + 8)')], {'cellAddr_p', 'cellAt_toNat'} | CLOSED),
    # router_back, added after the page was written, states the 681 of cost_main in its proof: written here before its first run with it
    'RX1': ([('tcost T.length M = 681', 'tcost T.length M = 680'), ('mm ≤ 684', 'mm ≤ 683')], {'cost_main', 'router_back'}),
    'RX2': ([('∃ mm, mm ≤ 684 ∧ S3.Returned (layS (Cu ilen)', '∃ mm, mm ≤ 683 ∧ S3.Returned (layS (Cu ilen)')], {'router_time_u'}),
    'RX3': ([('mm ≤ 684', 'mm ≤ 681')], {'run_time'}),
}
CLOSED_D = {'oneA_at', 'badType_at'}
RED_D = {
    'DM0': ([], set()),
    'DM1': ([('0x200001000000', '0x200000001000')], {'apart_code'}),
    'DM2': ([('0x200200000000', '0x200110000000'), ('p = 4399120252928', f'p = {0x200110000000 // 8}')], {'layD_ok', 'atHead', 'oneA_at'}),
    'DM3': ([('1 ≤ ilen o ∧ ilen o ≤ 15', '1 ≤ ilen o ∧ True')], {'bytes_k', 'bytes_loop'} | CLOSED_D),
    'DM4': ([('.ok o => word m 0 = 98', '.ok o => word m 0 = 99'), ('.error _ => word m 0 = 99', '.error _ => word m 0 = 98')], {'answer_of'} | CLOSED_D),
    'DM5': ([(' ∨\n      ((X86.runP (P ilen) n s).rip = X ∧ (X86.runP (P ilen) n s).stopped = false ∧ '
              'S3.rd (X86.runP (P ilen) n s).mem cb = S3.stRes) := by', ' ∨ False := by')], {'deflate_at'} | CLOSED_D),
}
# three facts about the 14,173 instructions that no control touches: the copies cite DM0's, which the kernel has evaluated
SHARE = [('(S3.allCode (C ilen) T M).length = 14173 := by kernel_rfl', '(S3.allCode (C ilen) T M).length = 14173 := S4DDM0.length_k ilen'),
         ('S3.needW M ≤ 512 := by decide +kernel', 'S3.needW M ≤ 512 := S4DDM0.need_main'),
         ('S3.needW x.2 ≤ 512 := by decide +kernel', 'S3.needW x.2 ≤ 512 := S4DDM0.need_table')] if deflate else []
RED, ids = (RED_D, ids[1:]) if deflate else (RED, ids)
todo = [ZERO] + (ids or [r for r in RED if r != ZERO])
text, owner = head, []                    # owner: the first line of each copy
for rid in todo:
    s = re.sub(rf'\b{NS}\b', f'{NS}{rid}', body).replace('kernel_rfl', f'kernel_rfl_{rid}')
    for a, b in RED[rid][0] + ([(x.replace('kernel_rfl', f'kernel_rfl_{rid}'), y) for x, y in SHARE] if rid != ZERO else []):
        assert s.count(a), (rid, a)
        s = s.replace(a, b)
    owner.append((text.count('\n') + 1, rid))
    text += s + '\n'
PROBE = ('#eval show Lean.Elab.Command.CommandElabM Unit from do\n'
         '  IO.println s!"S4-KM the code form VIRC.WCode.mop is in this compiler: {(← Lean.getEnv).contains `VIRC.WCode.mop}"\n')
text += '\n' + PROBE
path = f'{work}/{FILE}Reds.lean'
os.makedirs(work, exist_ok=True)
open(path, 'w', encoding='utf-8').write(text)
r = subprocess.run([os.environ.get('SALTBUILD', f'{K7}/../../saltbuild.sh'), path], cwd=K7, capture_output=True, text=True, errors='replace')
out = r.stdout + r.stderr
lines = text.split('\n')
fails = {rid: {} for rid in todo}
for n in map(int, re.findall(FILE + r'Reds\.lean:(\d+):\d+: error', out)):
    k = n
    while not re.match(r'(theorem|def|abbrev|elab) ', lines[k - 1]):
        k -= 1
    rid = [x for first, x in owner if first <= n][-1]
    fails[rid].setdefault(lines[k - 1].split()[1], []).append(lines[n - 1].strip()[:70])
ends = re.findall(r'saltbuild EXIT=\d+', out)
good = bool(ends)
for rid in todo:
    same = set(fails[rid]) == RED[rid][1]
    good &= same
    print(f'{rid} {"as recorded" if same else "NOT AS RECORDED"}: ' + ('; '.join(f'{d} ({v[0]})' for d, v in fails[rid].items()) or 'no error'))
km = re.findall(r'^S4-KM .*', out, flags=re.M)
print(*(km or ['no S4-KM line']), sep='\n')
good = good and bool(km)
print(f'AT-REDS-END {"ok" if good else "NOT OK"} ({ends[-1] if ends else "no EXIT line"})')
sys.exit(0 if good else 1)
