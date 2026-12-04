"""cv_port.py — the engine of the green ports onto T's `--cap-var` term (STATUS-vir row 585 stage 0b; generalized at row 586).

Not run directly: each program has a thin wrapper that holds its CONFIG and calls `run(argv, cfg)`:
  tools/mk_strlcpy_cv.py   (row 585: GreenStrlcpy1/2/V1/V2, namespace Brownfield.SL → GreenStrlcpyCv1/Cv2/CvV1/CvV2, Brownfield.SV)
  tools/mk_unesc_d6_cv.py  (row 586: GreenUnescD6/D6V1/D6V2, namespace Brownfield.SD → GreenUnescD6Cv/CvV1/CvV2, Brownfield.UV)
usage (through a wrapper): python3 -I tools/mk_<prog>_cv.py [--dry-run | --check] [--force]

What the engine does (it is row 585's mk_strlcpy_cv.py with every program-specific constant moved into the config; nothing is
typed into a proof):
- Each source's namespace body is split into top-level items (a docstring rides with the item after it). The split is checked
  lossless: the items re-joined equal the body byte for byte. The body's leading `open` lines (with any indented continuation
  line) are kept whole.
- An item is CARRIED iff its code (comments and docstrings stripped) names T's term (cfg roots) or a carried item, to a fixpoint
  over all the files. Every other declaration is the source's own and is OPENED from the source namespace by name (the list is
  derived per file from the names its carried code uses).
- Carried text gets exactly the renames in cfg['renames'] (word boundaries; each must fire at least once over all the files).
- Two carried items are REPLACED, not renamed: the source's instance by the CLOSED cap-var instance (Γ₀'s substitution order READ
  from the term's CAP-VAR header) and its entry equation by one whose right-hand side is tools/splice_entry_cv.py's stdout, taken
  whole.
- `section`/`variable`/`end` lines are carried; a section holding a non-carried declaration is refused. A `/-!` module-doc header
  is carried iff the next non-blank item is carried (a header over dropped items is dropped with them).
- `#print axioms` lines are carried for carried names (renamed); one is added for the entry equation in the first output.
- The header's provenance is cfg['row'], or cfg['rows'][<output module>] where that optional key names the output (row 607: m2's
  value files were added to a config whose first output was scored under another row; without the key every output is unchanged).
- cfg['exclude'] (optional, row 705) names dependents of the term that are NOT carried; each must be a dependent, and a carried item
  that names one is refused (the set is closed upward). They are dropped with their `#print axioms` lines. Without the key every
  output is unchanged.
- A top-level `open NS (a b …)` line after the body's leading opens (row 722) is carried iff a carried item after it in the same
  file names one of its names; a `/-!` header over it follows it. Any other `open` shape there is refused. A source without such a
  line splits and ports exactly as before.
- A column-0 `termination_by` or `decreasing_by` line (row 722: GreenCaresV2's `encW`) CONTINUES the item above it, with the
  indented lines after it; one with no item above it is refused. A source without such a line splits exactly as before.
- cfg['qualify'] (optional, row 722) maps an OPENED source name to a qualified form written at its uses in carried text, for a
  name another `open` of the output also brings into scope (VIRC.encW beside CS.encW). Each must be a source name that is not
  carried, must fire at least once, and must not survive unqualified. Without the key every output is unchanged.
- cfg['qualify'] may also name a source's LEAD-OPEN name from another namespace (row 722: GreenCaresP1V2's `open Brownfield.CS
  (… encW …)`); it is qualified at its uses and dropped from those open lines (a line left empty is dropped).
- A source that ends at its `end Brownfield.<ns>` line, with NO `#print axioms` lines after it (row 722: GreenCaresP1), has an
  empty tail and no prints. Any non-empty tail is judged as before.
Modes: default writes the outputs (refusing an existing one without --force); --dry-run writes nothing; --check writes nothing and
compares each output's text with the file on disk, byte for byte (rc 0 iff every output exists and is identical, else rc 1).
Refuses (rc 2) on: a lossy split, an unknown top-level shape, a rename that fires 0 times, a carried name left unrenamed that is
not a block lemma (cfg keep), a missing GENERATED marker on an existing output (without --force it refuses any existing output).
"""
import os
import re
import subprocess
import sys

STARTS = ('/--', '/-!', 'def ', 'theorem ', 'example ', 'section', 'variable ', 'end', 'open ')
# row 722: a well-founded definition's clauses, at column 0 after its body; they belong to the item above (never start one)
WFCLAUSE = ('termination_by', 'decreasing_by')
# row 722: a top-level `open NS (a b …)` line AFTER the body's leading opens (GreenCaresSizeV opens SR and CR above its closed
# control). It is CARRIED iff a carried item after it in the same file names one of the names it opens; any other `open` shape there
# (no name list, `open … in`, a continuation line) is refused. A source with no such line splits as before.
MIDOPEN = re.compile(r'open (\S+) \(([^()\n]*)\)')
IDENT = r"[A-Za-z_][A-Za-z0-9_'!?]*"
# the generated prose per cap count: (the header's "closed by …", the entry equation's slot phrase, the instance's substitution
# phrase). The two-cap entry is rows 585/586's text, byte for byte (their --check reads identical); row 588 added one cap.
CAPW = {1: ('its one cap', "the cap in the state's cap\n  slot", 'substituted once'),
        2: ('its two caps', "the caps in the state's two cap\n  slots", 'each substituted in turn')}


class Refused(Exception):
    pass


def refuse(msg):
    raise Refused(msg)


def word(name):
    return r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(name)


def strip_comments(t):
    t = re.sub(r'/-.*?-/', ' ', t, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', t)


def split(path, ns):
    s = open(path, encoding='utf-8').read()
    m = re.search(r'^namespace Brownfield\.%s\n(.*)^end Brownfield\.%s\n(.*)$' % (ns, ns), s, re.M | re.S)
    if not m:
        refuse('%s: no `namespace Brownfield.%s … end Brownfield.%s`' % (path, ns, ns))
    body, tail = m.group(1), m.group(2)
    lines = body.split('\n')
    # the open line(s) come first in the body; an indented line right after an open line (or its continuation) continues it
    opens = []
    while lines:
        ln = lines[0]
        cont = ln.startswith(' ') and opens and opens[-1] != '' and (opens[-1].startswith('open ') or opens[-1].startswith(' '))
        if ln.startswith('open ') or ln == '' or cont:
            opens.append(lines.pop(0))
        else:
            break
    items, cur = [], []
    for ln in lines:
        if ln.startswith(WFCLAUSE):
            if not cur:
                refuse('%s: %r with no item above it' % (path, ln[:40]))
            cur.append(ln)
            continue
        top = ln != '' and not ln.startswith(' ')
        if top and not ln.startswith(STARTS):
            refuse('%s: unknown top-level shape %r' % (path, ln[:40]))
        if ln == '':
            if cur:
                items.append(cur)
                cur = []
            items.append([''])
            continue
        # a top-level line starts a new item, unless the item so far is a docstring only (its first line `/--`, the rest indented)
        if top and cur and not (cur[0].startswith('/--') and all(c.startswith(' ') for c in cur[1:])):
            items.append(cur)
            cur = []
        cur.append(ln)
    if cur:
        items.append(cur)
    texts = ['\n'.join(i) for i in items]
    rebuilt = '\n'.join(opens + texts)
    if rebuilt != body:
        refuse('%s: the split is lossy (%d vs %d bytes)' % (path, len(rebuilt), len(body)))
    prints = re.findall(r'^#print axioms Brownfield\.%s\.(\S+)$' % ns, tail, re.M)
    # row 722 (the 171st head): a source that ENDS at its `end` line (GreenCaresP1, no #print lines) has an empty tail; it has no
    # prints. Any other tail is judged as before.
    if tail != '' and (tail.count('\n') != len(prints) + 1 or
                       any(not (l == '' or l.startswith('#print axioms ')) for l in tail.split('\n'))):
        refuse('%s: the tail is not only #print axioms lines' % path)
    return opens, texts, prints


def name_of(t):
    code = strip_comments(t).lstrip()
    m = re.match(r'(def|theorem) (%s)' % IDENT, code)
    return m.group(2) if m else None


def kind_of(t):
    if t.startswith('/-!'):
        return 'moddoc'
    code = strip_comments(t).lstrip()
    if t.startswith('open '):
        return 'open'
    for k in ('def ', 'theorem ', 'example ', 'section', 'variable ', 'end'):
        if code.startswith(k):
            return k.strip()
    return 'blank' if t.strip() == '' else '?'


def build(cfg, here):
    """Returns ({output module: text}, report lines). Raises Refused."""
    bf = os.path.join(os.path.dirname(here), 'Brownfield')
    sns, ons = cfg['src_ns'], cfg['out_ns']
    files = cfg['files']
    tl = os.path.join(bf, cfg['tl_file'])
    srcs = {}
    for sm, om, ex in files:
        srcs[sm] = split(os.path.join(bf, sm + '.lean'), sns)
    declared = {}
    for sm, _, _ in files:
        for t in srcs[sm][1]:
            n = name_of(t)
            if n:
                if n in declared:
                    refuse('%s declared twice' % n)
                declared[n] = sm
    # fixpoint: carried items
    carried = set()
    roots = cfg['roots']
    # row 600 (optional cfg 'default'): a program whose dispatcher DEFAULT holds memory ops has a different default under
    # --cap-var (its caps are letE-bound), so the source's literal default def is carried by force and REPLACED by the cap-var
    # term's own default, taken by tools/default_block_cv.py. Without the key, nothing here changes.
    dflt = cfg.get('default')
    if dflt:
        hits = [(sm, i) for sm, _, _ in files for i, t in enumerate(srcs[sm][1]) if name_of(t) == dflt['src']]
        if len(hits) != 1:
            refuse('default %s is declared %d times' % (dflt['src'], len(hits)))
        carried.add(hits[0])
    changed = True
    while changed:
        changed = False
        for sm, _, _ in files:
            for i, t in enumerate(srcs[sm][1]):
                key = (sm, i)
                if key in carried or kind_of(t) not in ('def', 'theorem', 'example'):
                    continue
                code = strip_comments(t)
                n = name_of(t)
                if n:   # the declaration's own name does not make it carried
                    code = re.sub(word(n), ' ', code, count=1)
                if any(re.search(word(r), code) for r in roots) or any(
                        re.search(word(name_of(srcs[s2][1][j])), code) for (s2, j) in carried if name_of(srcs[s2][1][j])):
                    carried.add(key)
                    changed = True
    # row 705 (optional cfg 'exclude'): dependents of T's term that the port does NOT carry (p1's file holds an item-5 pair that
    # names p2's movechk instance, and a refutation over the movechk term). Each excluded name must be a dependent (in the fixpoint
    # above), and the excluded set must be closed: a carried item that names an excluded one is refused, so nothing carried ever
    # opens a movechk dependent from the source. An excluded item is dropped like a non-carried one. Without the key, nothing changes.
    excl = set(cfg.get('exclude', ()))
    if excl:
        full = {name_of(srcs[s][1][j]): (s, j) for (s, j) in carried if name_of(srcs[s][1][j])}
        for n in sorted(excl):
            if n not in full:
                refuse('exclude %s is not a dependent of the term' % n)
            carried.discard(full[n])
        for (s, j) in carried:
            code = strip_comments(srcs[s][1][j])
            for n in sorted(excl):
                if re.search(word(n), code):
                    refuse('carried %s names excluded %s' % (name_of(srcs[s][1][j]) or 'an example', n))
    # row 722: mid-body `open NS (names)` lines, carried iff a carried item after them in the same file names one of their names
    opened = set()
    for sm, _, _ in files:
        for i, t in enumerate(srcs[sm][1]):
            if kind_of(t) != 'open':
                continue
            m = MIDOPEN.fullmatch(t)
            if not m:
                refuse('%s: an `open` after the body\'s leading opens is not `open NS (names)` on one line: %r' % (sm, t[:60]))
            names = m.group(2).split()
            if not names:
                refuse('%s: an `open` with an empty name list' % sm)
            if any(s2 == sm and j > i and any(re.search(word(n), strip_comments(srcs[sm][1][j])) for n in names)
                   for (s2, j) in carried):
                opened.add((sm, i))
    cnames = {name_of(srcs[s][1][j]) for (s, j) in carried if name_of(srcs[s][1][j])}
    ren = dict(cfg['renames'])
    keep, replaced = cfg['keep'], {cfg['inst_src'], cfg['eq_src']}
    if dflt:
        replaced.add(dflt['src'])
    for n in cnames:
        if n not in ren and n not in keep and n not in replaced:
            refuse('carried %s has no rename and is not in KEEP' % n)
    for n in list(ren) + sorted(keep):
        if n not in cnames and n != roots[0]:
            refuse('%s is renamed or kept but is not carried' % n)
    # row 722 (PREDICTIONS-CARES-ENCODE-FIXED-CV ADDENDUM 2): cfg['qualify'] (optional) maps an OPENED source name to a qualified
    # form, written at its uses in carried text: for a name that another `open` of the output also brings into scope (bf-433:
    # VIRC.encW beside CS.encW). Each must be a source name that is not carried and must fire; without the key nothing changes.
    qual = dict(cfg.get('qualify', {}))
    # row 722 (the 171st head, PREDICTIONS-CARES-ENCODE-CV): a qualify name may instead be one a source OPENS BY NAME from another
    # namespace in its leading `open X (…)` lines (GreenCaresP1V2: `open Brownfield.CS (… encW …)`, carried whole). Such a name is
    # then DROPPED from those lines in the output (its uses are qualified). A source-declared name (the 1.12.0 case) is unchanged.
    lead_open = set()
    for _s, (_opens, _texts, _prints) in srcs.items():
        for o in _opens:
            for mo in MIDOPEN.finditer(o):
                lead_open.update(mo.group(2).split())
    for n in qual:
        if n in cnames or (n not in declared and n not in lead_open):
            refuse('qualify names %s, which is not an opened source name' % n)
    qual_lead = {n for n in qual if n not in declared}
    # the closed instance: Γ₀'s order from the header
    hdr = re.search(r'Γ₀ = \[([^\]]*)\] \(index 0 first\)', open(tl, encoding='utf-8').read())
    if not hdr:
        refuse('no CAP-VAR header in %s' % tl)
    gamma = [g.strip() for g in hdr.group(1).split(',')]
    caps = cfg['caps']
    if sorted(gamma) != sorted(caps):
        refuse('Γ₀ %s is not %s' % (gamma, sorted(caps)))
    inst = cfg['inst_open']
    for g in gamma:
        inst = '(%s.subst 0 (.const (.cap %s) : Atom₂))' % (inst, caps[g])
    inst = inst[1:-1]
    sp = subprocess.run([sys.executable, '-I', os.path.join(here, 'splice_entry_cv.py'), tl, cfg['tl_def'], cfg['fat'],
                         ] + cfg['splice_args'] + ['--'] + ['%s=%s' % (g[4:], caps[g]) for g in gamma],
                        capture_output=True, text=True)
    if sp.returncode != 0:
        sys.stderr.write(sp.stderr)
        refuse('splice_entry_cv.py rc %d' % sp.returncode)
    rhs = sp.stdout.rstrip('\n')
    if '\n' in rhs:
        refuse('the spliced entry is not one line')
    iname, ename, params, applied = cfg['inst_out'], cfg['eq_out'], cfg['inst_params'], cfg['inst_applied']
    # the prose names the cap count (row 588: adler has ONE cap; rows 585/586 had two, and their text is unchanged)
    if len(gamma) not in CAPW:
        refuse('no prose for %d caps' % len(gamma))
    w_closed, w_slots, w_subst = CAPW[len(gamma)]
    e_def = ('/-- The CLOSED instance of %s cap-var term: Γ₀ = %s (index 0 first), %s (%s). -/\n'
             "def %s %s : Tm₂ := %s") % (
        cfg['prog'], '[' + ', '.join(gamma) + ']', w_subst, ', '.join('%s by %s' % (g, caps[g]) for g in gamma), iname, params,
        inst)
    e_eq = ('set_option maxRecDepth 200000 in\n'
            "/-- The closed instance folds to the entry with the dispatcher's fix atom as `%s` and %s"
            ' (the right-hand side is tools/splice_entry_cv.py\'s output, spliced by tools/%s, never typed). -/\n'
            "theorem %s %s : %s %s =\n    %s := rfl") % (cfg['fat'], w_slots, cfg['tool'], ename, params, iname, applied, rhs)
    d_def = None
    if dflt:
        dp = subprocess.run([sys.executable, '-I', os.path.join(here, 'default_block_cv.py'), tl, cfg['tl_def'] + '_body'],
                            capture_output=True, text=True)
        if dp.returncode != 0:
            sys.stderr.write(dp.stderr)
            refuse('default_block_cv.py rc %d' % dp.returncode)
        dtext = dp.stdout.rstrip('\n')
        if '\n' in dtext:
            refuse('the default block is not one line')
        d_def = ("/-- The DEFAULT block of %s cap-var dispatcher (the right-hand side is tools/default_block_cv.py's output, spliced\n"
                 '  by tools/%s, never typed). -/\n'
                 'def %s : Code := %s') % (cfg['prog'], cfg['tool'], dflt['out'], dtext)
    fired = {k: 0 for k in ren}
    qfired = {k: 0 for k in qual}
    report = []
    outs = {}
    for sm, om, ex in files:
        opens, texts, prints = srcs[sm]
        out_items, used = [], set()
        in_sec = False
        n_car = n_drop = n_open = 0
        for i, t in enumerate(texts):
            k = kind_of(t)
            if k == 'section':
                in_sec = True
                out_items.append(t)
                continue
            if k == 'end':
                in_sec = False
                out_items.append(t)
                continue
            if k in ('variable', 'blank'):
                out_items.append(t)
                continue
            if k == 'open':
                if (sm, i) in opened:
                    n_open += 1
                    out_items.append(t)
                else:
                    out_items.append(None)
                continue
            if k == 'moddoc':
                nxt = next((j for j in range(i + 1, len(texts)) if kind_of(texts[j]) != 'blank'), None)
                if nxt is not None and ((sm, nxt) in carried or (sm, nxt) in opened):
                    out_items.append(t)
                else:
                    out_items.append(None)
                continue
            n = name_of(t)
            if (sm, i) not in carried:
                if in_sec:
                    refuse('%s: section holds non-carried %s' % (sm, n))
                n_drop += 1
                out_items.append(None)
                continue
            n_car += 1
            if n == cfg['inst_src']:
                out_items.append(e_def)
                continue
            if n == cfg['eq_src']:
                out_items.append(e_eq)
                continue
            if dflt and n == dflt['src']:
                out_items.append(d_def)
                continue
            u = t
            for a, b in ren.items():
                u, c = re.subn(word(a), b.replace('\\', r'\\'), u)
                fired[a] += c
            for a, b in qual.items():
                u, c = re.subn(word(a), b.replace('\\', r'\\'), u)
                qfired[a] += c
            code = strip_comments(u)
            for dn in declared:
                if dn not in cnames and re.search(word(dn), code):
                    used.add(dn)
            out_items.append(u)
        # a dropped item and the blank line after it go together
        body, skip_blank = [], False
        for t in out_items:
            if t is None:
                skip_blank = True
                continue
            if skip_blank and t == '':
                skip_blank = False
                continue
            skip_blank = False
            body.append(t)
        # the generated replacements may use further source names (none expected): scan them too
        for dn in declared:
            if dn not in cnames and any(re.search(word(dn), strip_comments(x)) for x in (e_def, e_eq) if x in body):
                used.add(dn)
        pr = []
        for p in prints:
            if p in cnames:
                q = p
                for a, b in ren.items():
                    q = re.sub(word(a), b, q)
                pr.append('#print axioms Brownfield.%s.%s' % (ons, q))
        if om == files[0][1]:
            pr.insert(0, '#print axioms Brownfield.%s.%s' % (ons, ename))
        src_rel = 'Brownfield/%s.lean' % sm
        txt = ('/-\n  %s from %s (%s). Do not edit; regenerate.\n'
               '  The source\'s declarations that depend on T\'s term, re-targeted at %s `--cap-var` term closed by %s\n'
               '  (`%s`), under the generator\'s named renames and with the SAME tactic text; every other declaration is the\n'
               '  source\'s own, opened from Brownfield.%s by name.\n-/\n') % (cfg['mark'], src_rel,
                                                                             cfg.get('rows', {}).get(om, cfg['row']), cfg['prog'],
                                                                             w_closed, iname, sns)
        txt += ''.join('import %s\n' % m for m in ['Brownfield.' + sm] + ex)
        txt += '\nnamespace Brownfield.%s\n' % ons
        for o in opens:
            if o == '':
                continue
            hit = [n for n in qual_lead if re.search(word(n), o)]
            if hit:
                mo = re.fullmatch(r'open (\S+) \(([^()\n]*)\)', o)
                if not mo:
                    refuse('%s: qualify %s sits in an open line of another shape' % (sm, hit))
                rest = [x for x in mo.group(2).split() if x not in qual_lead]
                if not rest:
                    continue
                o = 'open %s (%s)' % (mo.group(1), ' '.join(rest))
            txt += o + '\n'
        if used:
            txt += 'open Brownfield.%s (%s)\n' % (sns, ' '.join(sorted(used)))
        txt += '\n' + '\n'.join(body).lstrip('\n')
        if not txt.endswith('\n'):
            txt += '\n'
        txt += 'end Brownfield.%s\n\n' % ons + ''.join(l + '\n' for l in pr)
        outs[om] = txt
        report.append('%-18s carried %2d dropped %2d opened %2d prints %d lines %d' % (
            om, n_car, n_drop, len(used), len(pr), txt.count('\n')))
        n_mid = sum(1 for i, t in enumerate(texts) if kind_of(t) == 'open')
        if n_mid:
            report.append('%-18s mid-body open lines %d: carried %d, dropped %d' % (om, n_mid, n_open, n_mid - n_open))
    for a, c in fired.items():
        if c == 0:
            refuse('rename %s fired 0 times' % a)
    # no old name survives in any output's code
    for om, txt in outs.items():
        code = strip_comments(txt)
        for a in list(ren) + sorted(replaced) + sorted(qual):
            if re.search(word(a), code):
                refuse('%s: old name %s survives' % (om, a))
    for a in qual:
        if qfired[a] == 0:
            refuse('qualify %s fired 0 times' % a)
    report.append('renames: ' + ' '.join('%s=%d' % (a, fired[a]) for a, _ in cfg['renames']))
    if qual:
        report.append('qualify: ' + ' '.join('%s→%s=%d' % (a, qual[a], qfired[a]) for a in qual))
    report.append('carried names (%d): %s' % (len(cnames), ' '.join(sorted(cnames))))
    report.append('closed instance: %s' % inst)
    return outs, report


def run(argv, cfg, here):
    dry, check, force = '--dry-run' in argv, '--check' in argv, '--force' in argv
    tag = os.path.basename(argv[0]) if argv else 'cv_port'
    try:
        outs, report = build(cfg, here)
    except Refused as e:
        print('%s: REFUSED, %s' % (tag, e), file=sys.stderr)
        return 2
    for r in report:
        print(r)
    bf = os.path.join(os.path.dirname(here), 'Brownfield')
    if check:
        bad = 0
        for om, txt in outs.items():
            p = os.path.join(bf, om + '.lean')
            if not os.path.exists(p):
                print('CHECK %s: MISSING' % om)
                bad += 1
                continue
            disk = open(p, encoding='utf-8').read()
            same = disk == txt
            bad += 0 if same else 1
            print('CHECK %s: %s (%d B generated, %d B on disk)' % (om, 'IDENTICAL' if same else 'DIFFERS', len(txt.encode('utf-8')),
                                                                  len(disk.encode('utf-8'))))
        print('CHECK %d of %d identical' % (len(outs) - bad, len(outs)))
        return 0 if bad == 0 else 1
    if dry:
        print('DRY RUN: nothing written')
        return 0
    for om, txt in outs.items():
        p = os.path.join(bf, om + '.lean')
        if os.path.exists(p):
            if not force:
                print('%s: REFUSED, %s exists (pass --force to regenerate)' % (tag, p), file=sys.stderr)
                return 2
            if cfg['mark'] not in open(p, encoding='utf-8').read().split('\n', 2)[1]:
                print('%s: REFUSED, %s exists and is not this tool\'s output' % (tag, p), file=sys.stderr)
                return 2
            open(p, 'w', encoding='utf-8').write(txt)
        else:
            with open(p, 'x', encoding='utf-8') as f:
                f.write(txt)
        print('wrote %s (%d B)' % (os.path.relpath(p, os.path.dirname(here)), len(txt.encode('utf-8'))))
    return 0
