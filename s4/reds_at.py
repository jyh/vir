#!/usr/bin/env python3
"""reds_at.py WORK [ID...]: the controls AM1 to AM5 of PREDICTIONS-S4-ROUTER-AT.md, and RX1 to RX3 of PREDICTIONS-S4-ROUTER-TIME.md. Each is one
change to a copy of RouterAt.lean.
reds_at.py WORK DM [ID...]: the same for DM1 to DM5 of PREDICTIONS-S4-DEFLATE-AT.md, with DeflateAt.lean.
The copies go into one file, each in a namespace of its own, so that they need one elaboration and one turn of the build lock (K7, the
k7 project; SALTBUILD, the build wrapper). Prints, for each, the declarations that fail and the first error of each, and exits 1 if they are not the
ones recorded below. The copies have no `#eval` and no `#print axioms`. The unchanged file goes in too, as AM0 or DM0: it must not fail.
The file ends with the S4-KM probe, and its line is printed: it shows over which compiler the copies were made, and that Lean got to the end.
It also exits 1 (a second read of #173) if the build's one exit line is not `saltbuild EXIT=1` when a copy must fail, or `saltbuild EXIT=0` when none
must; if any declaration in the output uses `sorry` (in either quotes: a read of #174 found that the warning Lean prints, in backquotes, was not seen);
if an error is a limit of the elaborator or the kernel (a timeout, a recursion depth, memory, simp's steps), which a change does not refute, wherever in
the error's text it is (the read of #174: only the first line was read, and the kernel's timeout, memory and simp's steps passed); or if an error falls
outside every copy: before the first, in another file, or with no position (the read of #174: only the copies' own file was read). Another file is
any path that, read from the build's directory, is not the file of copies this script wrote (a read of #175, F6: a file of the same name elsewhere, or a
longer name ending in it, was read as the copies'). An error's text is its lines up to the next message (a line `FILE:L:C: kind: ...`, or one that starts
`error:`, `warning:` or `info:`, with the colon AND a space: a line that is `info:` alone, or `info:` and a tab, goes on, so a limit after it is refused;
the same read, F2), an axiom answer in its exact form (a line `'NAME' depends on axioms: [` that ends at its first `]`, or, where the answer wraps, at a
comma with no `]` before it, or `'NAME' does not depend on any axioms` and nothing after; a read of #175, F1: an answer's first words were enough; a read of
#176: text after the `]` ended the error unread), or the next `saltbuild`, S4-KM or `Build completed` line (a round-2 read of #174: a line of text that merely started with
a quote or with the word `info` or `warning` ended it, and a limit after it passed). It does not read what an error says otherwise: a wrong
error at the recorded declaration passes. An error is charged to the nearest line above it that starts `theorem`, `def`, `abbrev` or `elab`, so a
declaration with a modifier would have its errors charged to the one above (neither file has one).
An ID that is not a control is refused, exit 2. s4/reds_checks.py tries these refusals with a stand-in for the build."""
import os, re, subprocess, sys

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
SHARE_D = [('(S3.allCode (C ilen) T M).length = 14173 := by kernel_rfl', '(S3.allCode (C ilen) T M).length = 14173 := S4DDM0.length_k ilen'),
           ('S3.needW M ≤ 512 := by decide +kernel', 'S3.needW M ≤ 512 := S4DDM0.need_main'),
           ('S3.needW x.2 ≤ 512 := by decide +kernel', 'S3.needW x.2 ≤ 512 := S4DDM0.need_table')]
PROBE = ('#eval show Lean.Elab.Command.CommandElabM Unit from do\n'
         '  IO.println s!"S4-KM the code form VIRC.WCode.mop is in this compiler: {(← Lean.getEnv).contains `VIRC.WCode.mop}"\n')
LIMIT = (r'deterministic\)? timeout|maximum recursion depth|deep recursion|maximum number of heartbeats|excessive memory|'
         r'maximum number of steps')
SORRY = r'declaration uses [`\']sorry[`\']'


def messages(out):
    """The build's messages, each [kind, file, line, text]: a line `FILE:L:C: kind: ...` (Lean's form) or one that starts `error`, `warning` or `info`
    (no position, or lake's form `kind: FILE:L:C: ...`, read as no position); its text runs to the next message or to a line that ends the messages."""
    msgs, cur = [], None
    for l in out.split('\n'):
        m = re.match(r'(\S+?):(\d+):\d+: (error|warning|info)\b(?:\([^)]*\))?: ?(.*)', l)
        k = re.match(r'(error|warning|info)(?:\([^)]*\))?: ', l)          # with its colon: a line of text that starts with the word goes on
        if m:
            cur = [m[3], m[1], int(m[2]), m[4]]
            msgs.append(cur)
        elif k:
            cur = [k[1], None, None, l]
            msgs.append(cur)
        elif re.match(r"saltbuild |S4-KM |Build completed|'\S+' depends on axioms: \[[^\]]*(?:\]|,)$|'\S+' does not depend on any axioms$", l):
            cur = None
        elif cur is not None:
            cur[3] += '\n' + l
    return msgs


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    work, K7, ids = os.path.abspath(sys.argv[1]), os.environ['K7'], sys.argv[2:]
    deflate = ids[:1] == ['DM']
    FILE, NS, ZERO = ('DeflateAt', 'S4D', 'DM0') if deflate else ('RouterAt', 'S4At', 'AM0')
    red, ids, share = (RED_D, ids[1:], SHARE_D) if deflate else (RED, ids, [])
    if set(ids) - set(red):
        print('not a control:', *sorted(set(ids) - set(red)))
        sys.exit(2)
    src = open(f'{here}/{FILE}.lean', encoding='utf-8').read()
    src = src[:src.index('#print axioms')]
    head, body = src[:src.index(f'namespace {NS}')], src[src.index(f'namespace {NS}'):]
    todo = [ZERO] + [r for r in (ids or red) if r != ZERO]
    text, owner = head, []                    # owner: the first line of each copy
    for rid in todo:
        s = re.sub(rf'\b{NS}\b', f'{NS}{rid}', body).replace('kernel_rfl', f'kernel_rfl_{rid}')
        for a, b in red[rid][0] + ([(x.replace('kernel_rfl', f'kernel_rfl_{rid}'), y) for x, y in share] if rid != ZERO else []):
            assert s.count(a), (rid, a)
            s = s.replace(a, b)
        owner.append((text.count('\n') + 1, rid))
        text += s + '\n'
    text += '\n' + PROBE
    path = f'{work}/{FILE}Reds.lean'
    os.makedirs(work, exist_ok=True)
    open(path, 'w', encoding='utf-8').write(text)
    r = subprocess.run([os.environ.get('SALTBUILD', f'{K7}/../../saltbuild.sh'), path], cwd=K7, capture_output=True, text=True, errors='replace')
    out = r.stdout + r.stderr
    lines = text.split('\n')
    fails, outside, limits = {rid: {} for rid in todo}, [], []
    for kind, f, n, text in messages(out):
        if kind != 'error':
            continue
        what = text.split('\n')[0]
        if f is None or os.path.normpath(os.path.join(K7, f)) != os.path.normpath(path) or n < owner[0][0]:
            outside.append(f'{f or "no position"}{f" line {n}" if f else ""}: {what[:110]}')
            continue
        k = n
        while not re.match(r'(theorem|def|abbrev|elab) ', lines[k - 1]):
            k -= 1
        rid = [x for first, x in owner if first <= n][-1]
        fails[rid].setdefault(lines[k - 1].split()[1], what[:110])
        if m := re.search(LIMIT, text):
            limits.append(f'{rid} line {n}: {what[:110]}' + ('' if m.start() < len(what) else f' ... {m[0]}'))
    ends = re.findall(r'^saltbuild EXIT=(\S*)', out, flags=re.M)
    want_exit = '1' if any(red[rid][1] for rid in todo) else '0'
    sorry = re.findall(rf'^.*{SORRY}.*$', out, flags=re.M)
    good = ends == [want_exit] and not sorry and not limits and not outside
    for rid in todo:
        same = set(fails[rid]) == red[rid][1]
        good &= same
        print(f'{rid} {"as recorded" if same else "NOT AS RECORDED"}: ' + (', '.join(fails[rid]) or 'no error'))
        for d, w in fails[rid].items():
            print(f'      {d}: {w}')
    for what, xs in (("declarations that use 'sorry', the warnings", [x[:160] for x in sorry]), ('errors that are limits, not refutations', limits),
                     ('errors outside every copy', outside)):
        if xs:
            print(f'{what}:', *xs, sep='\n      ')
    km = re.findall(r'^S4-KM .*', out, flags=re.M)
    print(*(km or ['no S4-KM line: Lean did not get to the end of the file']), sep='\n')
    good = good and bool(km)
    print(f'AT-REDS-END {"ok" if good else "NOT OK"} (exit lines {ends or "none"}; wanted [{want_exit}])')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()
