#!/bin/bash
# s4-master.sh NAME WORK [GREEN.tsv]: the three programs of S4, emitted by the compiler of a checkout instead of the one k7/ pins
# (PREDICTIONS-S4-MASTER.md). VIR = a full checkout of this repository whose s3/ project has its packages; SALTBUILD = the build wrapper.
# WORK gets a Lake project: that checkout's s3/ by path, and its l3/ and deflate/ source files as libraries. With GREEN.tsv, the router
# listing of a run without it, this is control MR2: F's length test has 25 for 24, in a copy, and the listing must differ from GREEN.tsv
# in that one instruction. Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; work=$2; red=${3:-}; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${VIR:?}" "${SALTBUILD:?}"
mkdir -p "$work/.lake" out; work=$(cd "$work" && pwd); VIR=$(cd "$VIR" && pwd)
echo "S4-MASTER checkout $(git -C "$VIR" rev-parse HEAD), sources changed since: $(git -C "$VIR" status --porcelain -- s3 compiler bridge l1 l2 l3/VIRL3 deflate/VIRDeflate | grep -c . || true)"
[ -e "$work/.lake/packages" ] || ln -s "$VIR/s3/.lake/packages" "$work/.lake/packages"
cp "$VIR/s3/lean-toolchain" "$work/lean-toolchain"
python3 - "$VIR" "$work" "$here" "$red" <<'E'
import json, os, shutil, sys
vir, work, here, red = sys.argv[1:]
l3 = f'{vir}/l3'
if red:
    l3 = f'{work}/l3'
    os.makedirs(f'{l3}/VIRL3', exist_ok=True)
    shutil.copy(f'{vir}/l3/VIRL3/Layout.lean', f'{l3}/VIRL3/Layout.lean')
    s = open(f'{vir}/l3/VIRL3/Router.lean', encoding='utf-8').read()
    i, j = s.index('def Fn : NT'), s.index('/-- U (inputs')
    f = s[i:j]
    assert f.count('(le (.i 24) (.v "n"))') == 1
    open(f'{l3}/VIRL3/Router.lean', 'w', encoding='utf-8').write(s[:i] + f.replace('(le (.i 24) (.v "n"))', '(le (.i 25) (.v "n"))') + s[j:])
open(f'{work}/lakefile.toml', 'w').write(f'''name = "s4master"

[[require]]
name = "s3"
path = "{vir}/s3"

[[lean_lib]]
name = "VIRL3"
srcDir = "{l3}"

[[lean_lib]]
name = "VIRDeflate"
srcDir = "{vir}/deflate"
''')
m = json.load(open(f'{vir}/s3/lake-manifest.json'))
for p in m['packages']:
    p['inherited'] = True
    if p['type'] == 'path':
        p['dir'] = os.path.normpath(f'{vir}/s3/{p["dir"]}')
m['packages'].insert(0, {'type': 'path', 'scope': '', 'name': 's3', 'manifestFile': 'lake-manifest.json', 'inherited': False,
                         'dir': f'{vir}/s3', 'configFile': 'lakefile.toml'})
m['name'] = 's4master'
json.dump(m, open(f'{work}/lake-manifest.json', 'w'), indent=1)
# Emit.lean, with other imports, and with its three environment variables as parameters, so that one run emits the three programs
s = open(f'{here}/Emit.lean', encoding='utf-8').read()
if red:
    t = open(f'{here}/lengths-router.tsv').read()
    n = dict(l.split('\t') for l in t.splitlines())
    assert 'mov rax, 25' not in n
    open(f'{work}/lengths.tsv', 'w').write(t + f'mov rax, 25\t{n["mov rax, 24"]}\n')
jobs = [('router', 'lengths-router.tsv', 'router'), ('routeru', 'lengths-router.tsv', 'routeru'), ('deflate', 'lengths.tsv', 'deflate')]
for a, b in [
    ('import K7.DriverKS\nimport K7.RouterProved\n', 'import S3.Driver3\nimport S3.Need3\nimport S3.Proved\nimport VIRL3.Router\nimport VIRDeflate.Dispatch\n'),
    ('def main : IO Unit := do', 'def main (aProg aTable aOut : String) : IO Unit := do'),
    ('if let some f ← IO.getEnv "S4_TABLE" then', 'if let some f := some aTable then'),
    ('let some out ← IO.getEnv "S4_OUT" | throw (IO.userError "S4_OUT is not set")', 'let out := aOut'),
    ('(← IO.getEnv "S4_PROG").getD "deflate"', 'aProg'),
    ('#eval S4.main\n', f'#eval S4.main "router" "{work}/lengths.tsv" "{work}/router.tsv"\n' if red else ''.join(f'#eval S4.main "{p}" "{here}/{t}" "{work}/{o}.tsv"\n' for p, t, o in jobs)),
]:
    assert s.count(a) == 1, (a, s.count(a))
    s = s.replace(a, b)
open(f'{here}/out/EmitMaster.lean', 'w', encoding='utf-8').write(s)
E
K7=$work SALTBUILD=$SALTBUILD S4_LEAN=out/EmitMaster.lean ./emit.sh "$name" "$here/lengths-router.tsv" /dev/null
python3 - "$work" "$here" "$red" <<'E'
import hashlib, re, sys
work, here, red = sys.argv[1:]
pins = re.findall(r'^  - (router without index checks|router|DEFLATE)\b.*?: ([0-9a-f]{64})', open(f'{here}/PREDICTIONS-S4-MASTER.md').read(), flags=re.M)
assert [p[0] for p in pins] == ['router', 'router without index checks', 'DEFLATE'], pins
if red:
    a, b = (open(p, encoding='utf-8').read().splitlines() for p in (red, f'{work}/router.tsv'))
    d = [(x.split('\t')[3], y.split('\t')[3]) for x, y in zip(a, b) if x != y]
    good = len(a) == len(b) and d == [('mov rax, 24', 'mov rax, 25')]
    print(f'S4-MASTER MR2 {"as predicted" if good else "NOT PREDICTED"}: {len(d)} of {len(a)} lines differ: {d[:3]}')
    sys.exit(0 if good else 1)
bad = 0
for (what, want), f in zip(pins, ['router', 'routeru', 'deflate']):
    b = open(f'{work}/{f}.tsv', 'rb').read()
    got = hashlib.sha256(b).hexdigest()
    bad += got != want
    print(f'S4-MASTER {what}: {b.count(bytes([10])) - 1} instructions, {"EQUAL to" if got == want else "DIFFERS from"} the pinned compiler\'s listing')
sys.exit(1 if bad else 0)
E
if [ -z "$red" ]; then
  for p in router:lengths-router.tsv routeru:lengths-router.tsv deflate:lengths.tsv; do
    python3 asm.py image "$work/${p%%:*}.tsv" "${p##*:}" "$work/${p%%:*}" > /dev/null
  done
  for i in image/*.bin; do cmp "$work/$(basename "$i")" "$i" && echo "S4-MASTER image $(basename "$i") equal"; done
fi
echo "S4-MASTER-END $name ok"
