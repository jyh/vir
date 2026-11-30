#!/usr/bin/env python3
"""vir harness: the counts C1-C6 of predictions/PREDICTIONS.md, computed from an arm's ARTIFACTS alone.

usage: count.py --arm lean|metaprl DIR        prints one line per count:  ARM Cn VALUE STATE  (tab-separated)
       STATE is MEASURED, EMPTY (the arm has no artifact of that kind yet; VALUE is 0), or UNMEASURED (no extractor yet).

Artifacts the LEAN arm leaves (lean/ in this tree, built only by ../saltbuild.sh):
  out/terms.txt     `#print` of every theorem on the I4 path (elaborated terms)   -> C1
  out/axioms.txt    `#print axioms` output                                      -> C4
  VIR/**/*.lean     sources: theorems named aux_* are AUX RULES                 -> C3, C5
  logs/*.log        saltbuild logs, one per invocation (carry `saltbuild EXIT=`) -> C6
The METAPRL arm's artifact names are fixed with mojave (vir's queue row 6); until then only C5 is read (*.ml / *.mli).
C2 has no extractor on either side until mojave's census label is known: it prints UNMEASURED, never 0.
"""
import argparse, datetime, os, re, subprocess, sys

# C1: the token class fixed in PREDICTIONS.md (elaborated-term spellings).
CAST_RE = re.compile(r'(?<![A-Za-z0-9_.])(HEq|cast|Eq\.mpr|Eq\.rec|heq_of_eq|eq_rec|Eq\.ndrec|Nat\.sub_sub)(?![A-Za-z0-9_])|▸|≍')  # ≍ = HEq's notation
STD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
AUX_RE = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+(?:[A-Za-z0-9_.]*\.)?aux_[A-Za-z0-9_]*', re.M)


AUX_NAME_RE = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+(?:[A-Za-z0-9_.]*\.)?(aux_[A-Za-z0-9_]*)', re.M)
DECL_RE = re.compile(r'^(?:/-[\s\S]*?-/\s*)?(?:@\[[^\]]*\]\s*)?(?:theorem|lemma|def|structure|inductive|instance|abbrev)\b', re.M)


def blocks(text):
    starts = [m.start() for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma|def|structure|inductive|instance|abbrev)\b', text, re.M)]
    starts.append(len(text))
    return [text[a:b] for a, b in zip(starts, starts[1:])]


def strip_shortcuts(text):
    # a theorem named *_casesplit is a recorded SHORTCUT (inputs I7) and is never scored
    return ''.join(b for b in blocks(text) if not re.match(r'(?:@\[[^\]]*\]\s*)?theorem\s+\S*_casesplit\b', b))


def scored_body(text):
    # the scored I4 proof: the theorem named router_fusion
    for b in blocks(text):
        if re.match(r'(?:@\[[^\]]*\]\s*)?theorem\s+(?:\S*\.)?router_fusion\b', b):
            return b
    return ''


def chain_tokens(block):
    # C5chain (row 10, one unit for both arms): whitespace tokens of the scored chain's proof script,
    # comments dropped; Lean: the text after the first `:= by`; MetaPRL: the c2-router.mp lines that `refine`
    if ':= by' in block:
        block = block.split(':= by', 1)[1]
    block = re.split(r'^end\b', block, flags=re.M)[0]   # a file-final proof ends at its namespace's `end`
    block = re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', block)
    return len(block.split())


def read(p):
    with open(p, 'rb') as f:
        return f.read().decode('utf-8', 'replace')


def files(d, exts):
    out = []
    for root, _, names in os.walk(d):
        for n in sorted(names):
            if n.endswith(exts):
                out.append(os.path.join(root, n))
    return sorted(out)


# ROW 19: each program's DECLARED file set. Whole-tree rows move whenever a file is added; the `.scoped` rows do not.
# Variants (Flat, Deep*, Router2Z, Exit*) are in no program's scope: they are scored only by their own rows.
PROGRAM_FILES = {'1': ('Core.lean', 'Rules.lean', 'Router.lean'),
                 '2': ('Core.lean', 'Rules.lean', 'Router.lean', 'Router2.lean'),
                 '3': ('Core.lean', 'Rules.lean', 'Router.lean', 'Router2.lean', 'Router3.lean')}


def lean(d, prog='1'):
    rows = []
    t = os.path.join(d, 'out', 'terms.txt')
    if os.path.isfile(t):
        tt = read(t)
        # split (amend-4): the slice_fuse path (slice_fuse and the Slice.* lemmas it uses) vs the rest
        tball = re.split(r'\n(?=(?:@\[[^\]]*\]\s*)?theorem\s)', tt)
        # ROW 15: the Int-offset VARIANT's prints (VIR.Z.*) are scored only by their own P2Z rows, never in the arm's pool
        tb = [b for b in tball if not re.match(r'(?:@\[[^\]]*\]\s*)?theorem\s+VIR\.Z\.', b)]
        rows.append(('C1', sum(len(CAST_RE.findall(b)) for b in tb), 'MEASURED'))
        def cnt(pat):
            return sum(len(CAST_RE.findall(b)) for b in tb if re.match(r'(?:@\[[^\]]*\]\s*)?theorem\s+' + pat, b))
        fl = cnt(r'\S*\.Flat\.')                      # L-FLAT control (P1b)
        sl = cnt(r'(?!\S*\.Flat\.)\S*(slice_fuse|\.Slice\.)')   # L-IDX slice_fuse path (P1)
        rows += [('C1slice', sl, 'MEASURED'), ('C1flat', fl, 'MEASURED'), ('C1rest', sum(len(CAST_RE.findall(b)) for b in tb) - sl - fl, 'MEASURED')]
        # amend-5 C1heq per program path: P1 = slice_fuse + Slice.heq_of/congr_heq/adv_adv_heq; P2 = slice_fuse_dep + congr_heq_dep + aux_advance_idx + heq_of/adv_adv_heq
        COE_RE = re.compile(r'↑|(?<![A-Za-z0-9_])Subtype\.val(?![A-Za-z0-9_])|(?<!Subtype)\.val(?![A-Za-z0-9_])|\.property(?![A-Za-z0-9_])')   # program 3 (PREDICTIONS-program3)
        HEQ = re.compile(r'(?<![A-Za-z0-9_.])(HEq|heq_of_eq)(?![A-Za-z0-9_])|≍')
        def heq(names):
            return sum(len(HEQ.findall(b)) for b in tball if re.match(r'(?:@\[[^\]]*\]\s*)?theorem\s+VIR\.(' + names + r')\s', b))
        rows += [('C1heq', heq(r'slice_fuse|Slice\.heq_of|Slice\.congr_heq|Slice\.adv_adv_heq'), 'MEASURED'),
                 ('P2.C1heq', heq(r'slice_fuse_dep|Slice\.congr_heq_dep|aux_advance_idx|Slice\.heq_of|Slice\.adv_adv_heq'), 'MEASURED'),
                 ('C1heqFlat', heq(r'Flat\.[A-Za-z0-9_.]+'), 'MEASURED'),
                 ('P2Z.C1heq', heq(r'Z\.slice_fuse_dep|Z\.SliceZ\.congr_heq_dep|Z\.aux_advance_idx|Z\.SliceZ\.heq_of|Z\.SliceZ\.adv_adv_heq'), 'MEASURED')]
        b3t = [b for b in tball if re.match(r'(?:@\[[^\]]*\]\s*)?theorem\s+VIR\.route_acl_safe\s', b)]
        b3f = [b for b in tball if re.match(r'(?:@\[[^\]]*\]\s*)?theorem\s+VIR\.route_acl_safe_flat\s', b)]
        if b3f:   # amend-9: the L-FLAT control for program 3
            rows += [('P3F.C1coe', sum(len(COE_RE.findall(b)) for b in b3f), 'MEASURED')]
        if b3t:   # program 3: EMPTY until the theorem is printed, never a 0 that reads as T1 falsified
            rows += [('P3.C1heq', heq(r'route_acl_safe'), 'MEASURED'), ('P3.C1coe', sum(len(COE_RE.findall(b)) for b in b3t), 'MEASURED')]
        else:
            rows += [('P3.C1coe', 0, 'EMPTY')]
    else:
        rows.append(('C1', 0, 'EMPTY'))
    src = files(os.path.join(d, 'VIR'), ('.lean',))
    # a sentinel decl between files, so a file-final block never absorbs the next file's header (2nd vir head, row 25)
    text = '\ndef vir_file_boundary : Nat := 0\n'.join(read(p) for p in src)
    scored = strip_shortcuts(text)
    if src:
        # C2 (provisional extractor, written after the Lean arm's first green; amend-4): term-mode side proofs.
        # cond = the hypotheses a conditional rule demands at its use inside the scored I4 proof; wf = all others.
        side = len(re.findall(r'\(by |\bby have[^\n]*omega', scored))
        body = scored_body(scored)
        cond = len(re.findall(r'\(by ', body))
        rows += [('C2wf', side - cond, 'MEASURED'), ('C2cond', cond, 'MEASURED'), ('C2', side, 'MEASURED')]
        # P2's Lean figure (9) was read when VIR/ held only program 1's files; this row reproduces it as the tree grows
        p1 = [p for p in src if os.path.basename(p) in ('Core.lean', 'Rules.lean', 'Router.lean')]
        if len(p1) == 3:
            s1 = strip_shortcuts(''.join(read(p) for p in p1))
            rows.append(('C2.p1files', len(re.findall(r'\(by |\bby have[^\n]*omega', s1)), 'MEASURED'))
        declared = set(m.group(1) for m in AUX_NAME_RE.finditer(text))
        used = {a for a in declared if re.search(r'(?<![A-Za-z0-9_])' + re.escape(a) + r'(?![A-Za-z0-9_])', body)}
        rows += [('C3', len(used), 'MEASURED'), ('C3declared', len(declared), 'MEASURED')]
        rows.append(('C5chain', chain_tokens(body), 'MEASURED'))
        # PROGRAM 2 (predictions-program2): the scored chain is router2_fusion
        b2 = next((b for b in blocks(scored) if re.match(r'theorem\s+router2_fusion\b', b)), '')
        if b2:
            u2 = {a for a in declared if re.search(r'(?<![A-Za-z0-9_])' + re.escape(a) + r'(?![A-Za-z0-9_])', b2)}
            rows += [('P2.C3', len(u2), 'MEASURED'), ('P2.C2cond', len(re.findall(r'\(by ', b2)), 'MEASURED'),
                     ('P2.C5chain', chain_tokens(b2), 'MEASURED')]
        # PROGRAM 3 (PREDICTIONS-program3, fixed before any proof): the scored theorem is route_acl_safe
        b3 = next((b for b in blocks(scored) if re.match(r'theorem\s+route_acl_safe\b', b)), '')
        if b3:
            u3 = {a for a in declared if re.search(r'(?<![A-Za-z0-9_])' + re.escape(a) + r'(?![A-Za-z0-9_])', b3)}
            rows += [('P3.C3', len(u3), 'MEASURED'), ('P3.C2cond', len(re.findall(r'\(by ', b3)), 'MEASURED'),
                     ('P3.C5chain', chain_tokens(b3), 'MEASURED')]
        b3d = next((b for b in blocks(scored) if re.match(r'theorem\s+route_acl_safe_deep\b', b)), '')
        if b3d:   # row 26, exploratory (no prediction pinned)
            rows += [('P3D.C5chain', chain_tokens(b3d), 'MEASURED'), ('P3D.C2cond', len(re.findall(r'\(by ', b3d)), 'MEASURED')]
        b3s = next((b for b in blocks(scored) if re.match(r'theorem\s+route_acl_safe_flat\b', b)), '')
        if b3s:
            rows += [('P3F.C5chain', chain_tokens(b3s), 'MEASURED'), ('P3F.ctxCleared', len(re.findall(r'\bclear\s', b3s)), 'MEASURED')]
        # ROW 15 (amend-7): the Int-offset variant's scored chain, router2z_fusion
        bz = next((b for b in blocks(scored) if re.match(r'theorem\s+router2z_fusion\b', b)), '')
        if bz:
            uz = {a for a in declared if re.search(r'(?<![A-Za-z0-9_])' + re.escape(a) + r'(?![A-Za-z0-9_])', bz)}
            rows += [('P2Z.C3', len(uz), 'MEASURED'), ('P2Z.C2cond', len(re.findall(r'\(by ', bz)), 'MEASURED'),
                     ('P2Z.C5chain', chain_tokens(bz), 'MEASURED'),
                     ('P2Z.ctxCleared', len(re.findall(r'\bclear\s', bz)), 'MEASURED')]
        # L-DEEP (row 9): aux rules are constructors of Step; used = referenced in router_fusion_deep_steps
        dblk = next((b for b in blocks(scored) if re.match(r'theorem\s+router_fusion_deep_steps\b', b)), '')
        if dblk:
            dec = set(re.findall(r'^\s*\|\s*(aux_[A-Za-z0-9_]*)', text, re.M))
            giv = set(re.findall(r'^\s*\|\s*(slice_fuse|guard_merge|read_comm|beta_lin|dce_atom|const_fold|guard_true)\b', text, re.M))
            u = {a for a in dec if re.search(r'\.' + a + r'\b', dblk)}
            g = {a for a in giv if re.search(r'\.' + a + r'\b', dblk)}
            rows += [('C3deep', len(u), 'MEASURED'), ('C3deepGivenUsed', len(g), 'MEASURED'), ('C5chainDeep', chain_tokens(dblk), 'MEASURED'),
                     ('C2deepCond', len(re.findall(r'\(by ', dblk)), 'MEASURED')]
        # L-DEEP PROGRAM 2 (row 13): the same reading over router2_fusion_deep_steps (VIR.Deep2.Step)
        d2 = next((b for b in blocks(scored) if re.match(r'theorem\s+router2_fusion_deep_steps\b', b)), '')
        if d2:
            dec = set(re.findall(r'^\s*\|\s*(aux_[A-Za-z0-9_]*)', text, re.M))
            giv = set(re.findall(r'^\s*\|\s*(slice_fuse|guard_merge|read_comm|beta_lin|dce_atom|const_fold|guard_true)\b', text, re.M))
            u = {a for a in dec if re.search(r'\.' + a + r'\b', d2)}
            g = {a for a in giv if re.search(r'\.' + a + r'\b', d2)}
            rows += [('P2.C3deep', len(u), 'MEASURED'), ('P2.C3deepGivenUsed', len(g), 'MEASURED'),
                     ('P2.C5chainDeep', chain_tokens(d2), 'MEASURED'), ('P2.C2deepCond', len(re.findall(r'\(by ', d2)), 'MEASURED'),
                     ('P2.ctxHolds', len(re.findall(r'\.mem\b', d2)), 'MEASURED')]
        # ROW 18 (amend-8): the own-conjunct variant's chain, router2s_fusion_deep_steps (VIR.Deep2S.StepS)
        ds = next((b for b in blocks(scored) if re.match(r'theorem\s+router2s_fusion_deep_steps\b', b)), '')
        if ds:
            dec = set(re.findall(r'^\s*\|\s*(aux_[A-Za-z0-9_]*)', text, re.M))
            u = {a for a in dec if re.search(r'\.' + a + r'\b', ds)}
            rows += [('P2S.C3deep', len(u), 'MEASURED'), ('P2S.ctxHolds', len(re.findall(r'\.mem\b', ds)), 'MEASURED'),
                     ('P2S.C2deepCond', len(re.findall(r'\(by ', ds)), 'MEASURED'), ('P2S.C5chainDeep', chain_tokens(ds), 'MEASURED')]
    else:
        rows += [('C2', 0, 'EMPTY'), ('C3', 0, 'EMPTY')]
    a = os.path.join(d, 'out', 'axioms.txt')
    if os.path.isfile(a):
        found = set()
        for m in re.finditer(r'\[([^\]]*)\]', read(a)):
            found |= {x.strip() for x in m.group(1).split(',') if x.strip()}
        rows.append(('C4', len(found - STD_AXIOMS), 'MEASURED'))
    else:
        rows.append(('C4', 0, 'EMPTY'))
    rows += size(src)
    sc = [p for p in src if os.path.basename(p) in PROGRAM_FILES[prog]]
    if len(sc) == len(PROGRAM_FILES[prog]):
        st = strip_shortcuts(''.join(read(p) for p in sc))
        sside = len(re.findall(r'\(by |\bby have[^\n]*omega', st))
        rows.append(('C2.scoped', sside, 'MEASURED'))
        rows += [(c + '.scoped', v, m) for c, v, m in size(sc)]
    else:
        rows.append(('C2.scoped', 0, 'EMPTY'))
    logs = files(os.path.join(d, 'logs'), ('.log',))
    n = sum(len(re.findall(r'^saltbuild EXIT=\d+', read(p), re.M)) for p in logs)
    rows.append(('C6', n, 'MEASURED') if logs else ('C6', 0, 'EMPTY'))
    rows.append(('C6.scope', 0, 'UNSCOPED'))   # build logs are not per-program; C6 stays whole-tree
    return rows


def size(src):
    if not src:
        return [('C5', 0, 'EMPTY')]
    lines = toks = 0
    for p in src:
        for ln in read(p).splitlines():
            if ln.strip():
                lines += 1
                toks += len(ln.split())
    return [('C5', lines, 'MEASURED'), ('C5tok', toks, 'MEASURED')]


FORM_UNFOLD_RE = re.compile(r'(?<![A-Za-z0-9_])unfold_(read_u32|vguard|guard|advance|let_lin|let_atom|vreturn|vdrop)(?![A-Za-z0-9_])')


def metaprl(d, sfx=''):
    """d = the arm's root holding vir-metaprl/ (theory) and vir-arm-tools/ (scripts, driver runs).
    The extractor names were agreed with mojave @[bus] (vir's queue row 6)."""
    th = os.path.join(d, 'vir-metaprl', 'theories', 'vir', 'vir' + sfx + '.ml')
    tools = os.path.join(d, 'vir-arm-tools')
    if not os.path.isfile(th):
        return [(c, 0, 'EMPTY') for c in ('C1', 'C2', 'C3', 'C4', 'C5', 'C6')]
    rows = []
    steps = files(os.path.join(tools, 'steps'), ('.mp',))
    rows.append(('C1', sum(len(CAST_RE.findall(read(p))) for p in steps), 'MEASURED'))
    # C2: indented child-goal labels in the per-step C2 replays (amend-1: wf / equality / any premise of a conditional rule)
    lab = {'wf': 0, 'equality': 0, 'assertion': 0}
    for f in (('runs-c2-router.txt', 'runs-c2-lemmas.txt') if not sfx else ('runs-c2-router' + sfx + '.txt',)):
        fp = os.path.join(tools, f)
        if os.path.isfile(fp):
            for m in re.finditer(r'^[ \t]+\.\.\.\.(wf|equality|assertion)\.\.\.\.', read(fp), re.M):
                lab[m.group(1)] += 1
    # GENERATED convention (row 12): mpdrive's `=== CHILDREN k: <labels>` line (direct children of each refine; mojave c7df66d)
    gen = {'wf': 0, 'equality': 0, 'assertion': 0}; have_children = False; off_path = {}
    wf_stmt = 0   # row 31 (EXPLORATORY, post-proof): wf children of a bare `refine (dT 0);;` = the statement's well-formedness
    for f in (('runs-c2-router.txt', 'runs-c2-lemmas.txt') if not sfx else ('runs-c2-router' + sfx + '.txt', 'runs-c2-lemmas.txt')):
        fp = os.path.join(tools, f)
        if os.path.isfile(fp):
            txt = read(fp)
            cmds = dict(re.findall(r'^=== STEP (\d+) \[[^\]]*\][^:]*:: (.*)$', txt, re.M))
            # PATH RULE (row 14): a lemma replay counts only for a lemma the program's scored chain USES.
            # The replay file switches lemma at `cd "/vir/vir/<name>"`; the router replay is the path itself.
            lemma_at = {}; cur = None
            for k in sorted(cmds, key=int):
                lm = re.match(r'cd "/vir/vir/([A-Za-z0-9_]+)"', cmds[k])
                if lm:
                    cur = lm.group(1)
                lemma_at[k] = cur
            chain_fp = os.path.join(tools, 'steps', 'c2-router' + sfx + '.mp')
            chain_txt = read(chain_fp) if os.path.isfile(chain_fp) else ''
            for m in re.finditer(r'^=== CHILDREN (\d+):(.*)$', txt, re.M):
                have_children = True
                # CLOSER residuals are not generated obligations (mojave @[bus]): a step that runs omegaT
                if 'omegaT' in cmds.get(m.group(1), ''):
                    continue
                if f == 'runs-c2-lemmas.txt':
                    lem = lemma_at.get(m.group(1))
                    if lem is None or not re.search(r'(?<![A-Za-z0-9_])' + re.escape(lem) + r'(?![A-Za-z0-9_])', chain_txt):
                        off_path[lem] = off_path.get(lem, 0) + sum(1 for w in m.group(2).split() if w in gen)
                        continue
                for w in m.group(2).split():
                    if w in gen:
                        gen[w] += 1
                        if w == 'wf' and re.fullmatch(r'refine \(dT 0\);;\s*', cmds.get(m.group(1), '')):
                            wf_stmt += 1
    if have_children:
        rows += [('C2genWf', gen['wf'], 'MEASURED'), ('C2genEq', gen['equality'], 'MEASURED'),
                 ('C2genCond', gen['assertion'], 'MEASURED'), ('C2gen', sum(gen.values()), 'MEASURED'),
                 ('C2genWf.stmt', wf_stmt, 'EXPLORATORY'), ('C2genWf.proof', gen['wf'] - wf_stmt, 'EXPLORATORY')]
        for lem, n in sorted((k or '?', v) for k, v in off_path.items()):
            rows.append(('C2genOffPath:' + lem, n, 'EXCLUDED'))
    rows += [('C2wf', lab['wf'], 'MEASURED'), ('C2eq', lab['equality'], 'MEASURED'),
             ('C2cond', lab['assertion'], 'MEASURED'), ('C2', sum(lab.values()), 'MEASURED')]
    # C3: aux rules USED by the scored chain script, plus A.2-form unfolds (amend-3)
    ml = read(th)
    if sfx:   # program 2's module imports program 1's, where the aux rules are declared
        base = os.path.join(d, 'vir-metaprl', 'theories', 'vir', 'vir.ml')
        if os.path.isfile(base):
            ml = read(base) + '\n' + ml
    declared = set(re.findall(r'^\s*interactive(?:_rw)?\s+(aux_[A-Za-z0-9_]*)', ml, re.M))
    chain = os.path.join(tools, 'steps', 'c2-router' + sfx + '.mp')
    body = read(chain) if os.path.isfile(chain) else ''
    used = {a for a in declared if re.search(r'(?<![A-Za-z0-9_])' + re.escape(a) + r'(?![A-Za-z0-9_])', body)}
    forms = set(m.group(1) for m in FORM_UNFOLD_RE.finditer(body))
    rows += [('C3', len(used) + len(forms), 'MEASURED'), ('C3strict', len(used), 'MEASURED'), ('C3declared', len(declared), 'MEASURED')]
    rows.append(('C4', len(re.findall(r'^\s*prim(?:_rw)?\s', ml, re.M)), 'MEASURED'))
    rows += metaprl_c5(d, tools, sfx)
    rows.append(('C5chain', len(' '.join(l for l in body.splitlines() if l.strip().startswith('refine')).split()), 'MEASURED'))
    # C6 is PROGRAM-SCOPED (mojave @[bus]; ARM11): program 1's sessions are runs-NN.txt, program N's runs-pN-NN.txt.
    # Until 2026-11-01 (3rd vir head) --program 2/3 read program 1's files. This post-dates the proofs; C6 is no T-prediction.
    run_re = r'/runs-\d+\.txt$' if not sfx else r'/runs-p' + re.escape(sfx) + r'-\d+\.txt$'
    runs = [p for p in files(tools, ('.txt',)) if re.search(run_re, p)]
    refines = sum(len(re.findall(r'^=== STEP .*:: refine', read(p), re.M)) for p in runs)
    rows += [('C6sessions', len(runs), 'MEASURED'), ('C6refines', refines, 'MEASURED')]
    return rows


def metaprl_c5(d, tools, sfx):
    """C5 (rows 32, 34): mojave's MANIFEST vir-arm-tools/STORED.tsv (@[bus]; lemma rows @[bus]) names, per program,
    each stored script, its archive and its theorem. A theorem's block in a shared script runs from the `cd` naming it
    (`cd "/vir/vir/<t>"` or `cd "../<t>"`) to the next `cd`; a script with no such cd is taken whole.
    C5 = refine lines over every row of the program · C5tok = their whitespace tokens (C5chain's unit) · C5lex = LEXICAL
    tokens of each refine's argument (mojave's unit) · C5.inArchive = arguments found, whitespace-normalised, as a `String`
    node of the row's .prla · C5.main = refine lines of the program's FIRST row. Post-dates every proof; no direction."""
    man = os.path.join(tools, 'STORED.tsv')
    prog = sfx or '1'
    if not os.path.isfile(man):
        return [('C5', 0, 'UNMEASURED')]
    mrows = [f for f in (ln.split('\t') for ln in read(man).splitlines()[1:]) if len(f) >= 4 and f[0] == prog]
    if not mrows:
        return [('C5', 0, 'UNMEASURED')]
    norm = lambda t: ' '.join(t.split())
    lex = re.compile(r"[A-Za-z_][A-Za-z_0-9']*|\d+|<<|>>|[^\sA-Za-z_0-9]")
    lines_all, inarch, have_arch, main = [], 0, False, None
    for _, script, arch, thm in mrows:
        sp, ap = os.path.join(tools, script), os.path.join(d, arch)
        if not os.path.isfile(sp):
            return [('C5', 0, 'MISSING')]
        src = [l.strip() for l in read(sp).splitlines()]
        start = next((k for k, l in enumerate(src) if re.fullmatch(r'cd "(?:/vir/vir\d*/|\.\./)' + re.escape(thm) + r'";;', l)), None)
        if start is not None:
            # ends at the next cd naming ANOTHER theorem (`..`, `../<ident>`, `/vir/vir*/<other>`), never at a subgoal cd
            # (`cd "1"`, `cd "../2"`, `cd "/vir/vir3/<thm>/2/1"`) — those are inside the proof
            def other(l):
                m = re.fullmatch(r'cd "(.*)";;', l)
                if not m:
                    return False
                t = m.group(1)
                if t == '..':
                    return True
                m2 = re.fullmatch(r'\.\./([A-Za-z_][A-Za-z_0-9]*)', t) or re.fullmatch(r'/vir/vir\d*/([A-Za-z_][A-Za-z_0-9]*)(?:/.*)?', t)
                return bool(m2) and m2.group(1) != thm
            end = next((k for k in range(start + 1, len(src)) if other(src[k])), len(src))
            src = src[start:end]
        lines = [l for l in src if l.startswith('refine')]
        if main is None:
            main = len(lines)
        stored = set()
        if os.path.isfile(ap):
            have_arch = True
            # the archive QUOTES a string only when it must: `String "(dT 0)"` but `String (autoT)` and `String logicAutoT` bare
            stored = {norm(q if q else bare) for q, bare in re.findall(r'^P\t\S+\tString (?:"(.*)"|(\S+))$', read(ap), re.M)}
        inarch += sum(1 for l in lines if norm(re.sub(r';;\s*$', '', l)[len('refine'):]) in stored)
        lines_all += lines
    args = [re.sub(r';;\s*$', '', l)[len('refine'):] for l in lines_all]
    return [('C5', len(lines_all), 'MEASURED'), ('C5tok', len(' '.join(lines_all).split()), 'MEASURED'),
            ('C5lex', sum(len(lex.findall(a)) for a in args), 'MEASURED'), ('C5.main', main, 'MEASURED'),
            ('C5.inArchive', inarch, 'MEASURED' if have_arch else 'EMPTY')]

CC_LAYERS = {'layer0': ('AsWritten', 'Repaired'), 'layer1': ('Steps', 'Paths'), 'layer2': ('Bridge', 'Refines')}


def compiler(repo, sha, compose, compose_sha=None):
    """vir's queue row 40 (exploratory, POST-PROOF, no prediction): the compiler application's proof size.
    repo = paris's spike, read AT `sha` by `git show` (the working tree moves); compose = vir's compose/ dir.
    Layers: layer0 the programs + concrete controls, layer1 per-address steps + exit paths, layer2 the
    abstraction bridge + the refinement. Units are C5's: non-blank lines (C5) and whitespace tokens (C5tok)."""
    import subprocess
    def show(path):
        r = subprocess.run(['git', '-C', repo, 'show', f'{sha}:{path}'], capture_output=True, text=True)
        return r.stdout if r.returncode == 0 else None
    ls = subprocess.run(['git', '-C', repo, 'ls-tree', '--name-only', sha, 'Router/'], capture_output=True, text=True)
    if ls.returncode != 0:
        return [('CC.spike.C5', 0, 'EMPTY')]
    names = sorted(n for n in ls.stdout.split() if n.endswith('.lean'))
    texts = {os.path.basename(n)[:-5]: show(n) or '' for n in names}
    def sz(ts):
        lines = [ln for t in ts for ln in t.splitlines() if ln.strip()]
        return len(lines), sum(len(ln.split()) for ln in lines)
    rows = []
    for k, mods in CC_LAYERS.items():
        a, b = sz([texts.get(m, '') for m in mods])
        rows += [(f'CC.{k}.C5', a, 'MEASURED'), (f'CC.{k}.C5tok', b, 'MEASURED')]
    a, b = sz(texts.values())
    rows += [('CC.spike.C5', a, 'MEASURED'), ('CC.spike.C5tok', b, 'MEASURED')]
    th = sum(len(re.findall(r'^theorem\s', t, re.M)) for t in texts.values())
    if compose and compose_sha:
        # row 45: read compose/Compose/*.lean AT a vir sha (paths relative to `compose`, so `./`)
        r = subprocess.run(['git', '-C', compose, 'ls-tree', '-r', '--name-only', compose_sha, 'Compose/'],
                           capture_output=True, text=True)
        csrc = sorted(n for n in r.stdout.split() if n.endswith('.lean')) if r.returncode == 0 else []
        ctexts = [subprocess.run(['git', '-C', compose, 'show', f'{compose_sha}:./{n}'], capture_output=True,
                                 text=True).stdout for n in csrc]
    else:
        csrc = files(os.path.join(compose, 'Compose'), ('.lean',)) if compose else []
        ctexts = [read(p) for p in csrc]
    a, b = sz(ctexts)
    rows += [('CC.compose.C5', a, 'MEASURED' if csrc else 'EMPTY'), ('CC.compose.C5tok', b, 'MEASURED' if csrc else 'EMPTY')]
    th += sum(len(re.findall(r'^theorem\s', t, re.M)) for t in ctexts)
    rows += [('CC.theorems', th, 'MEASURED'), ('CC.sha', sha, 'PINNED')]
    if compose_sha:
        rows.append(('CC.compose.sha', compose_sha, 'PINNED'))
    elif compose:
        rows.append(('CC.compose.sha', 'WORKTREE', 'UNPINNED'))
    return rows


# amend-10 (B′, the Lean mirror): read from lean/VIRB/ alone, so VIR/'s rows never move. Every row is per theorem.
BP_THEOREMS = {'1': 'router_fusion_bp', '2': 'router2_fusion_bp', '3': 'route_acl_safe_bp'}


def leanbp(d):
    """d = lean/VIRB. Reads the NEWEST logs/audit-bp-*.log (terms + axioms) and every logs/*.log (C6)."""
    logs = files(os.path.join(d, 'logs'), ('.log',))
    audits = [p for p in logs if re.search(r'/audit-bp-\d+\.log$', p)]
    if not audits:
        return [('B.audit', 0, 'EMPTY')]
    t = read(sorted(audits)[-1])
    HEQ = re.compile(r'(?<![A-Za-z0-9_.])(HEq|heq_of_eq)(?![A-Za-z0-9_])|≍')
    COE = re.compile(r'↑|(?<![A-Za-z0-9_])Subtype\.val(?![A-Za-z0-9_])|(?<!Subtype)\.val(?![A-Za-z0-9_])|\.property(?![A-Za-z0-9_])')
    blocks = re.split(r'\n(?=(?:@\[[^\]]*\]\s*)?theorem\s)', t)
    rows = [('B.audit', 1, 'READ:' + os.path.basename(sorted(audits)[-1]))]
    for prog, name in BP_THEOREMS.items():
        b = [x for x in blocks if re.match(r'theorem VIR\.BPrime\.' + name + r'\s', x)]
        if not b:
            rows.append(('BP%s.C1heq' % prog, 0, 'EMPTY')); continue
        rows += [('BP%s.C1heq' % prog, sum(len(HEQ.findall(x)) for x in b), 'MEASURED'),
                 ('BP%s.C1coe' % prog, sum(len(COE.findall(x)) for x in b), 'MEASURED')]
        ax = re.search(r"'VIR\.BPrime\." + name + r"' depends on axioms: \[([^\]]*)\]", t)
        extra = [a.strip() for a in ax.group(1).split(',')] if ax else []
        rows.append(('BP%s.C4' % prog, len(set(extra) - STD_AXIOMS), 'MEASURED' if ax else 'EMPTY'))
    for struct, prog in (('Carrier', '1'), ('Carrier2', '2')):
        m = re.search(r'structure VIR\.BPrime\.' + struct + r' .*?fields:\n(.*?)\nconstructor:', t, re.S)
        if m:
            own = len([l for l in m.group(1).splitlines() if l.strip()])
            rows.append(('BP%s.C4vir' % prog, own, 'MEASURED'))
    rows.append(('B.control', 1 if re.search(r"'control_sorry_bp' depends on axioms: \[sorryAx\]", t) else 0, 'MEASURED'))
    rows.append(('B.C6', sum(len(re.findall(r'^saltbuild EXIT=\d+', read(p), re.M)) for p in logs), 'MEASURED'))
    rows.append(('B.C6.scope', 0, 'LOGGED-RUNS-ONLY'))   # runs whose log was overwritten are not counted (RESULTS-4)
    return rows


# amend-10 (B′, the MetaPRL arm; vir's queue row 64). Read from a vir-metaprl checkout at mojave's PUBLIC B′ sha, whose
# tools snapshot is theories/vir/vir-arm-tools. EXPLORATORY by amend-10 on the MetaPRL side; rows per program.
# Rule boxes and primitive steps come from MetaPRL's status_all, which no file in the snapshot records: they stay Q.
BPM = {'1': ('vir', 'router_fuse'), '2': ('vir2', 'router2_fuse'), '3': ('vir3', 'route_acl_safe')}


def metaprlbp(d):
    """d = a dir holding vir-metaprl/ at the B′ sha."""
    root = os.path.join(d, 'vir-metaprl', 'theories', 'vir')
    tools = os.path.join(root, 'vir-arm-tools')
    if not os.path.isfile(os.path.join(tools, 'COUNTS-metaprl-bprime.md')):
        return [('BM.snapshot', 0, 'EMPTY')]
    rows = []
    prims = 0
    for prog, (mod, thm) in sorted(BPM.items()):
        ml = os.path.join(root, mod + '.ml')
        np_ = len(re.findall(r'^\s*prim(?:_rw)?\s', read(ml), re.M)) if os.path.isfile(ml) else 0
        prims += np_
        step = os.path.join(tools, 'steps', 'bp-' + mod + '.mp')
        run = os.path.join(tools, 'runs-bp-' + mod + '.txt')
        if not (os.path.isfile(step) and os.path.isfile(run)):
            rows.append(('BM%s.run' % prog, 0, 'EMPTY')); continue
        st, txt = read(step), read(run)
        end = re.search(r'^=== END steps=(\d+) ok=(\d+) err=(\d+) rc=(\d+)', txt, re.M)
        rows.append(('BM%s.replay' % prog, 1 if end and end.group(3) == '0' and end.group(4) == '0' else 0,
                     'MEASURED' if end else 'NO-END-LINE'))
        rows.append(('BM%s.C1' % prog, len(CAST_RE.findall(st)), 'MEASURED'))
        rows.append(('BM%s.prims' % prog, np_, 'MEASURED'))
        # SCOPE (one rule for the script and the run): a `cd` to an absolute path /vir/<mod>/<rule>[/<subgoal>...] sets the
        # current rule; a RELATIVE cd ("3", "../2") moves inside the current rule's proof tree and keeps it; any other
        # absolute cd leaves every rule. Program 3 navigates its proof by both forms (a first needle stopping at the
        # next cd read its chain as 13 tokens).
        def scope(cmd, cur):
            c = re.match(r'cd "([^"]*)"', cmd.strip())
            if not c:
                return cur
            path = c.group(1)
            if not path.startswith('/'):
                return cur
            a = re.match(r'/vir/' + re.escape(mod) + r'/([A-Za-z0-9_]+)(?:/|$)', path)
            return a.group(1) if a else None
        cur, chain_lines = None, []
        for ln in st.splitlines():
            cur = scope(ln, cur)
            if cur == thm and ln.strip().startswith('refine'):
                chain_lines.append(ln)
        rows.append(('BM%s.C5chain' % prog, len(' '.join(chain_lines).split()), 'MEASURED' if chain_lines else 'EMPTY'))
        rows.append(('BM%s.refines.thm' % prog, len(chain_lines), 'MEASURED'))
        # generated children over the WHOLE session (lemmas included) and over the theorem's own steps
        cmds = dict(re.findall(r'^=== STEP (\d+) \[[^\]]*\][^:]*:: (.*)$', txt, re.M))
        at, cur = {}, None
        for k in sorted(cmds, key=int):
            cur = scope(cmds[k], cur)
            at[k] = cur
        whole = {'wf': 0, 'equality': 0, 'assertion': 0}; own = dict(whole)
        for c in re.finditer(r'^=== CHILDREN (\d+):(.*)$', txt, re.M):
            if 'omegaT' in cmds.get(c.group(1), ''):
                continue
            for w in c.group(2).split():
                if w in whole:
                    whole[w] += 1
                    if at.get(c.group(1)) == thm:
                        own[w] += 1
        rows += [('BM%s.C2genWf' % prog, whole['wf'], 'MEASURED'), ('BM%s.C2genEq' % prog, whole['equality'], 'MEASURED'),
                 ('BM%s.C2genCond' % prog, whole['assertion'], 'MEASURED'),
                 ('BM%s.C2gen.thm' % prog, sum(own.values()), 'MEASURED')]
    rows.append(('BM.prims', prims, 'MEASURED'))
    # B4 (the A.2 transcription check, theory virtc): a tc rule is CLOSED when it is entered by `cd "/vir/virtc/<rule>"`
    # and every refine under it ran [ok] and left NO children. Read from the run transcript, never from
    # verdicttc.expected (an expectation, not a verdict). Limit: a goal closed by the replay, not status_all's "complete".
    st, run = os.path.join(tools, 'steps', 'tc.mp'), os.path.join(tools, 'runs-tc.txt')
    if os.path.isfile(st) and os.path.isfile(run):
        txt = read(run)
        steps = re.findall(r'^=== STEP (\d+) \[([^\]]*)\][^:]*:: (.*)$', txt, re.M)
        kids = {k: v.split() for k, v in re.findall(r'^=== CHILDREN (\d+):(.*)$', txt, re.M)}
        rules, cur = {}, None
        for k, status, cmd in steps:
            c = re.match(r'cd "/vir/virtc/([A-Za-z0-9_]+)"', cmd.strip())
            if c:
                cur = c.group(1); rules[cur] = {'refines': 0, 'bad': 0}
            elif cmd.strip().startswith('cd '):
                cur = None
            elif cur and cmd.strip().startswith('refine'):
                rules[cur]['refines'] += 1
                if status != 'ok' or k not in kids or kids[k]:
                    rules[cur]['bad'] += 1
        closed = sum(1 for r in rules.values() if r['refines'] and not r['bad'])
        rows += [('BMtc.rules', len(rules), 'MEASURED'), ('BMtc.closed', closed, 'MEASURED')]
    else:
        rows.append(('BMtc.rules', 0, 'EMPTY'))
    return rows


# amend-11 (the VIR PROGRAM, vir's queue row 76). d = virp. Rows P.*: V1 (C4vir), V2a (binder lemmas by D1's frozen
# operator list), the `ins` lemmas reported BESIDE V2a (not on the list), V6 (fixpoints), the audit and C6.
P_OPS = ('subst', 'shift', 'rename')     # D1; `lift`/`weaken` join only if VIRP DEFINES one (def/abbrev), never a theorem name


def p_statement(block):
    """A theorem's STATEMENT: its text after the declared name, up to the proof (`:=`) or its first match arm."""
    m = re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+\S+', block)
    rest = block[m.end():] if m else block
    cut = [i for i in (rest.find(':='), rest.find('\n  |')) if i >= 0]
    return rest[:min(cut)] if cut else rest


def leanp(d, sub='VIRP', tag='P'):
    src = files(os.path.join(d, sub), ('.lean',))
    if not src:
        return [(tag + '.src', 0, 'EMPTY')]
    text = '\n'.join(re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', read(p)) for p in src)
    ops = list(P_OPS) + re.findall(r'^(?:def|abbrev)\s+(?:\S*\.)?(lift|weaken)\b', text, re.M)
    op_re = re.compile(r'(?<![A-Za-z0-9_])(?:[A-Za-z0-9_]+\.)*(' + '|'.join(ops) + r')(?![A-Za-z0-9_])')
    ins_re = re.compile(r'(?<![A-Za-z0-9_.])ins(?![A-Za-z0-9_])')
    thms = [b for b in blocks(text) if re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\b', b)]
    stm = [p_statement(b) for b in thms]
    binder = sum(1 for x in stm if op_re.search(x))
    ins_only = sum(1 for x in stm if ins_re.search(x) and not op_re.search(x))
    rows = [(tag + '.src', len(src), 'MEASURED'), (tag + '.theorems', len(thms), 'MEASURED'),
            (tag + '.C4vir', len(re.findall(r'^\s*(?:axiom|opaque|constant)\s', text, re.M)), 'MEASURED'),
            (tag + '.binder', binder, 'MEASURED'), (tag + '.binder.insOnly', ins_only, 'BESIDE'),
            (tag + '.fix', len(re.findall(r'(?<![A-Za-z0-9_])(?:Part|PFun)\.fix(?![A-Za-z0-9_])', text)), 'MEASURED')]
    # S5 (inputs/vir-program-inputs.md, EXPLORATORY): the separation model's theorems, from VIRP/Sep.lean alone
    sep = [p for p in src if os.path.basename(p) == 'Sep.lean']
    if sep:
        st = re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', read(sep[0]))
        sth = [b for b in blocks(st) if re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\b', b)]
        rows += [(tag + '.sep.theorems', len(sth), 'EXPLORATORY'),
                 (tag + '.sep.laws', sum(1 for b in sth if re.search(r'(?<![A-Za-z0-9_])(union|Disj|emp)(?![A-Za-z0-9_])', p_statement(b))
                                    and not re.search(r'(?<![A-Za-z0-9_])(denote|own)(?![A-Za-z0-9_])', p_statement(b))), 'EXPLORATORY')]
    else:
        rows.append((tag + '.sep.theorems', 0, 'EMPTY'))
    logs = files(os.path.join(d, 'logs'), ('.log',))
    audits = [p for p in logs if re.search(r'/audit-\d+\.log$', p)]
    if audits:
        t = read(sorted(audits)[-1])
        ax = re.findall(r"depends on axioms: \[([^\]]*)\]", t)
        extra = set(a.strip() for g in ax for a in g.split(',')) - STD_AXIOMS
        rows += [(tag + '.audit', len(ax) + len(re.findall(r'does not depend on any axioms', t)), 'READ:' + os.path.basename(sorted(audits)[-1])),
                 (tag + '.C4', len(extra), 'MEASURED')]
    else:
        rows.append((tag + '.audit', 0, 'EMPTY'))
    ctl = [p for p in logs if re.search(r'/audit-control-\d+\.log$', p)]
    rows.append((tag + '.control', 1 if ctl and re.search(r"'control_sorry' depends on axioms: \[[^\]]*sorryAx", read(sorted(ctl)[-1])) else 0, 'MEASURED'))
    rows.append((tag + '.C6', sum(len(re.findall(r'^saltbuild EXIT=\d+', read(p), re.M)) for p in logs), 'MEASURED'))
    return rows

# amend-13 (layer L1, vir's queue row 94). d = l1. The leanp rows on VIRL1/ (W1 = L1.C4vir, W2a = L1.binder, W6 = L1.fix and
# the audit), plus W6's LEASTNESS uses (the fixpoint's approximation characterisation or its least-prefixed-point rule), W6b's
# continuity theorems (a statement mentioning ωScottContinuous), and the mutants: a mutant log counts RED only if its LAST
# `saltbuild EXIT=N` line has N != 0. A mutant log with no EXIT line is UNREAD, never red.
def leanl1(d):
    rows = leanp(d, 'VIRL1', 'L1')
    src = files(os.path.join(d, 'VIRL1'), ('.lean',))
    text = '\n'.join(re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', read(p)) for p in src)
    thms = [b for b in blocks(text) if re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\b', b)]
    # BESIDE W2a (never in it: amend-13 froze the token list before the count was read): statements that mention the LIST half
    # of the mutual substitution (`substL`) and no token on the list.
    op_re = re.compile(r'(?<![A-Za-z0-9_])(?:[A-Za-z0-9_]+\.)*(' + '|'.join(P_OPS) + r')(?![A-Za-z0-9_])')
    rows.append(('L1.binder.substLOnly', sum(1 for b in thms if re.search(r'(?<![A-Za-z0-9_])(?:[A-Za-z0-9_]+\.)*substL(?![A-Za-z0-9_])', p_statement(b))
                                          and not op_re.search(p_statement(b))), 'BESIDE'))
    rows.append(('L1.leastness', len(re.findall(r'(?<![A-Za-z0-9_])Part\.(?:Fix\.mem_iff|Fix\.fix_le|fix_le)(?![A-Za-z0-9_])', text)), 'MEASURED'))
    rows.append(('L1.continuity', sum(1 for b in thms if re.search(r'ωScottContinuous', p_statement(b))), 'MEASURED'))
    muts = [p for p in files(os.path.join(d, 'logs'), ('.log',)) if re.search(r'/mutant-\d+\.log$', p)]
    red = unread = 0
    for p in muts:
        ex = re.findall(r'^saltbuild EXIT=(\d+)', read(p), re.M)
        if not ex:
            unread += 1
        elif ex[-1] != '0':
            red += 1
    rows += [('L1.mutants', len(muts), 'MEASURED'), ('L1.mutants.red', red, 'MEASURED'), ('L1.mutants.unread', unread, 'MEASURED')]
    return rows


# amend-16 (layer L2, vir's queue rows 105-106). d = l2. The leanp rows on VIRL2/ (Y1 = L2.C4vir, Y8 = L2.fix and the audit),
# plus: Y4, the frame rule's explicit binder groups (`theorem frame`'s statement; the rule's own two are R and the triple, so
# a side condition is any third group); Y3, the ⊢₂ family in the frame theorem's TRANSITIVE closure, read from the newest
# logs/closure-NNN.log (l2/Closure.lean), REFUSED (row Y3.control = 0) unless the PROOF control's line reads typing2 > 0 in the
# same log (a closure that follows statements only reads it 0: l2 mutant-001); Y7, statements mentioning the mask or its
# split (EXPLORATORY); Y6, the acceptance-program theorems present by name.
Y6_NAMES = ('M1_typed', 'M1_triple', 'M1_meaning', 'M2_typed', 'M2_triple', 'M2_meaning', 'M3_typed', 'M3_no_triple',
            'M3_meaning', 'M4_untyped', 'M4_triple', 'M4_leak', 'M4_meaning', 'M5_typed', 'M5_triple', 'M5_meaning')

Y5_ROUTE = ('SemBase.lean', 'MaskLemmas.lean', 'Subst2.lean', 'Runtime.lean', 'Progress.lean', 'RTSubst.lean',
            'OwnAll.lean', 'Preservation.lean', 'Y5.lean')



STEP_RE = re.compile(r'(?<![A-Za-z0-9_])(?:Step₂|Steps₂|stepFn₂|run₂)[A-Za-z0-9_₂.]*')  # run₂_steps counts (ARM38 H)
LOCALITY_RE = re.compile(r'(?<![A-Za-z0-9_])(load_at|store_at|free_at|alloc_axiom|op_frame|[A-Za-z0-9_]*local[A-Za-z0-9_]*)(?![A-Za-z0-9_])')


def proof_of(block):
    """A theorem's PROOF: its text after the statement (amend-18 Z5/Z6/Z8; amend-19 I3)."""
    st = p_statement(block)
    i = block.find(st) + len(st) if st else 0
    return block[i:]


def leanl3(d):
    """amend-18 Z rows on the Lean L3 arm (VIRL3). Theorem blocks are found over the comment-stripped files; a FILE-FINAL
    block runs to the end of its file (selftest ARM38's fixture H puts R4 last)."""
    rows = leanp(d, 'VIRL3', 'L3')
    src = files(os.path.join(d, 'VIRL3'), ('.lean',))
    per = {os.path.basename(p): re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', read(p)) for p in src}
    thm = {}
    for k in sorted(per):
        for b in blocks(per[k]):
            m = re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.]+)', b)
            if m:
                thm[m.group(1)] = b
    names = ['F_typed', 'U_typed', 'R2', 'R3', 'R4', 'R5_contents', 'R5_frame', 'R6', 'R7', 'R8']
    have = [n for n in names if n in thm]
    rows.append(('L3.rows.present', len(have), 'MEASURED:of %d:%s' % (len(names), ','.join(have) or '-')))
    alltext = '\n'.join(per[k] for k in sorted(per))
    rows.append(('L3.Z2.casts', len(CAST_RE.findall(alltext)), 'MEASURED:CAST_RE over VIRL3'))
    rows.append(('L3.Z3.tripleInR2File', len(re.findall(r'(?<![A-Za-z0-9_])Triple(?![A-Za-z0-9_])', per.get('Inequality.lean', ''))),
                 'MEASURED:Inequality.lean' if 'Inequality.lean' in per else 'EMPTY'))
    rows.append(('L3.Z5.stepInR4', len(STEP_RE.findall(proof_of(thm.get('R4', '')))), 'MEASURED' if 'R4' in thm else 'EMPTY'))
    rows.append(('L3.Z5.stepInFile', len(STEP_RE.findall(per.get('RouterTriple.lean', ''))),
                 'BESIDE:RouterTriple.lean (the derived if / let-ret rules\' determinism helpers)'))
    r5 = proof_of(thm.get('R5_frame', ''))
    rows.append(('L3.Z6.frameApps', len(re.findall(r'(?<![A-Za-z0-9_.])frame(?![A-Za-z0-9_])', r5)), 'MEASURED' if r5 else 'EMPTY'))
    rows.append(('L3.Z6.localityCited', len(LOCALITY_RE.findall(r5)), 'MEASURED' if r5 else 'EMPTY'))
    terms = per.get('Router.lean', '') + per.get('Layout.lean', '')
    rows.append(('L3.Z7.fixInTerms', len(re.findall(r'(?<![A-Za-z0-9_])fix(?![A-Za-z0-9_])', terms)), 'MEASURED:Router+Layout'))
    for n in ('R7', 'R8'):
        pr = proof_of(thm.get(n, ''))
        rows.append(('L3.Z8.%sProofLines' % n, len([l for l in pr.splitlines() if l.strip() and l.strip() not in (':=', 'by', ':= by')]),
                     'MEASURED' if n in thm else 'EMPTY'))
    tok = {k: len(v.split()) for k, v in per.items()}
    for k in sorted(tok):
        rows.append(('L3.C5.' + k[:-5], tok[k], 'BESIDE:whitespace tokens, comments stripped'))
    rowfile = {'R1': ['Typing.lean'], 'R2': ['Inequality.lean'], 'R3': ['Rollback.lean', 'Sym.lean'],
               'R4R5': ['RouterTriple.lean'], 'R6': ['Trace.lean'], 'R7R8': ['Refusals.lean']}
    c5 = {r: sum(tok.get(f, 0) for f in fs) for r, fs in rowfile.items()}
    other = max((v, r) for r, v in c5.items() if r != 'R3') if len(c5) > 1 else (0, '-')
    rows.append(('L3.Z4.R3C5', c5.get('R3', 0), 'MEASURED:Rollback+Sym'))
    rows.append(('L3.Z4.maxOtherC5', other[0], 'MEASURED:' + other[1]))
    return rows


IND_NAMES = ('ind_ty', 'ind_atom', 'ind_atoms', 'ind_tm', 'three_sorted_induction')
STD_AX = {'propext', 'Classical.choice', 'Quot.sound'}
NONPROOF_RE = re.compile(r'^\s*(?:include\b|mutual\b|end\b|set_option\b|section\b|variable\b|namespace\b|open\b|:=\s*$|by\s*$|:=\s*by\s*$)')


def leanind(d):
    """amend-19 on the Lean arm: DIR is the L1 project (l1/), the rule in VIRL1/Induction.lean."""
    p = os.path.join(d, 'VIRL1', 'Induction.lean')
    if not os.path.exists(p):
        return [('IND.src', 0, 'EMPTY')]
    text = re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', read(p))
    thm = {}
    for b in blocks(text):
        m = re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.]+)', b)
        if m:
            thm[m.group(1)] = b
    lines = 0
    for n in IND_NAMES:
        if n in thm:
            lines += len([l for l in proof_of(thm[n]).splitlines() if l.strip() and not NONPROOF_RE.match(l)])
    aux = [n for n in thm if n not in IND_NAMES]
    rows = [('IND.I3.theorems', len([n for n in IND_NAMES if n in thm]), 'MEASURED:of %d' % len(IND_NAMES)),
            ('IND.I3.proofLines', lines, 'MEASURED:proof bodies of the five, statements and include/mutual/end lines excluded'),
            ('IND.I3.auxLemmas', len(aux), 'MEASURED:' + (','.join(aux) or '-')),
            ('IND.I3.proofTokens', sum(len(proof_of(thm[n]).split()) for n in IND_NAMES if n in thm), 'BESIDE:for I4(b)'),
            ('IND.I6.w3Premises', len(re.findall(r'\(X\d+\s*:', text)), 'MEASURED')]
    logs = sorted(q for q in files(os.path.join(d, 'logs'), ('.log',)) if re.search(r'/ind-audit-\d+\.log$', q))
    if logs:
        t = read(logs[-1])
        ax = re.findall(r"depends on axioms: \[([^\]]*)\]", t)
        bad = [a for a in ax if not {x.strip() for x in a.split(',')} <= STD_AX]
        rows.append(('IND.I2.audited', len(ax) + len(re.findall(r'does not depend on any axioms', t)), 'READ:' + os.path.basename(logs[-1])))
        rows.append(('IND.I2.nonStandard', len(bad), 'MEASURED'))
    else:
        rows += [('IND.I2.audited', 0, 'EMPTY'), ('IND.I2.nonStandard', 0, 'EMPTY')]
    return rows


def leanl2(d):
    rows = leanp(d, 'VIRL2', 'L2')
    src = files(os.path.join(d, 'VIRL2'), ('.lean',))
    text = '\n'.join(re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', read(p)) for p in src)
    thms = [b for b in blocks(text) if re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\b', b)]
    fr = [b for b in thms if re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+frame\s', b)]
    if fr:
        st = p_statement(fr[0])
        rows.append(('L2.Y4.frameExplicitBinders', len(re.findall(r'\(\s*[^():]+?\s*:', st)), 'MEASURED'))
    else:
        rows.append(('L2.Y4.frameExplicitBinders', 0, 'EMPTY'))
    logs = sorted(p for p in files(os.path.join(d, 'logs'), ('.log',)) if re.search(r'/closure-\d+\.log$', p))
    if logs:
        t = read(logs[-1])
        def t2(name):
            m = re.search(r'closure ' + re.escape(name) + r': constants \d+ · VIRL2 \d+ · typing2 (\d+)', t)
            return int(m.group(1)) if m else None
        ctl = t2('control_proof_uses_typing')
        ok = 1 if ctl is not None and ctl > 0 else 0
        rows.append(('L2.Y3.control', ok, 'READ:' + os.path.basename(logs[-1])))
        for nm in ('VIRL2.frame', 'VIRL2.op_frame'):
            v = t2(nm)
            rows.append(('L2.Y3.' + nm.split('.')[-1], v if (v is not None and ok) else 0,
                         ('MEASURED' if ok else 'REFUSED:control') if v is not None else 'EMPTY'))
    else:
        rows.append(('L2.Y3.control', 0, 'EMPTY'))
    rows.append(('L2.Y7.maskLemmas', sum(1 for b in thms if re.search(r'(?<![A-Za-z0-9_])(?:Split|Mask\.\w+)(?![A-Za-z0-9_])', p_statement(b))), 'EXPLORATORY'))
    names = set(re.findall(r'^(?:theorem|lemma)\s+(\S+)', text, re.M))
    rows.append(('L2.Y6.theorems', sum(1 for n in Y6_NAMES if n in names), 'MEASURED:of%d' % len(Y6_NAMES)))
    rows.append(('L2.continuity', sum(1 for b in thms if re.search(r'ωScottContinuous', p_statement(b))), 'MEASURED'))
    # amend-16 Y5 (vir's queue row 124; selftest ARM36): the two theorems by name; fuel tokens in THEIR statements (Y5 is
    # FALSIFIED if it cannot be stated without fuel); bound premises inside the ⊢₂ inductives (FALSIFIED under (ii) if ⊢₂
    # needs one; each block cut at its namespace's `end`). Y7 (EXPLORATORY): the C5 size of the nine route files.
    y5 = {}
    for b in thms:
        m = re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+(y5_closed|y5_open)\s', b)
        if m:
            y5[m.group(1)] = b
    rows.append(('L2.Y5.closed', 1 if 'y5_closed' in y5 else 0, 'MEASURED'))
    rows.append(('L2.Y5.open', 1 if 'y5_open' in y5 else 0, 'MEASURED'))
    fuel = r'(?<![A-Za-z0-9_])(?:Nat|fuel|run₂?|stepFn₂?)(?![A-Za-z0-9_₂])'
    rows.append(('L2.Y5.fuelInStatement', sum(len(re.findall(fuel, p_statement(b))) for b in y5.values()),
                 'MEASURED' if y5 else 'EMPTY'))
    typ = [re.split(r'^end\b', b, flags=re.M)[0] for b in blocks(text) if re.match(r'inductive\s+HasType[AL]?₂\s', b)]
    rows.append(('L2.Y5.boundsInTyping', sum(len(re.findall(r'<|≤|InRegion|lookup', b)) for b in typ),
                 ('MEASURED:%d blocks' % len(typ)) if typ else 'EMPTY'))
    route = [p for p in src if os.path.basename(p) in Y5_ROUTE]
    sz = size(route)
    rows.append(('L2.Y7.semTypingC5', sz[0][1], 'EXPLORATORY:%d of %d files' % (len(route), len(Y5_ROUTE))))
    rows.append(('L2.Y7.semTypingC5tok', sz[-1][1], 'EXPLORATORY'))
    return rows


# amend-11 V3 (vir's queue row 87): how many of the CENTRAL DEFINITIONS one commit EDITS, as opposed to adds beside them.
# Lean names fixed by amend-11 (term syntax, step relation, typing relation, denotation). A definition is EDITED iff its
# declaration block exists at BOTH shas and its text differs. A block that only exists at `ext` is an ADDITION, and it is
# reported beside the count, never in it. The MetaPRL extractor is owed when the arm's file and declaration names are posted.
V3_LEAN = ('Tm', 'Step', 'HasType', 'den')


def git_show(repo, sha, path):
    r = subprocess.run(['git', '-C', repo, 'show', '%s:%s' % (sha, path)], capture_output=True)
    return r.stdout.decode('utf-8', 'replace') if r.returncode == 0 else None


def lean_decls(text):
    out = {}
    for b in blocks(re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', text)):
        m = re.match(r'(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma|def|structure|inductive|instance|abbrev)\s+(\S+)', b)
        if m:
            out[m.group(1)] = re.sub(r'\s+', ' ', b).strip()
    return out


def v3(repo, base, ext, prefix):
    r = subprocess.run(['git', '-C', repo, 'ls-tree', '-r', '--name-only', ext, prefix], capture_output=True, text=True)
    paths = [x for x in r.stdout.split() if x.endswith('.lean')]
    if not paths:
        return [('V3.edited', 0, 'EMPTY')]
    before, after = {}, {}
    for p in paths:
        b, a = git_show(repo, base, p), git_show(repo, ext, p)
        if b is not None:
            before.update(lean_decls(b))
        if a is not None:
            after.update(lean_decls(a))
    rows = []
    edited = [n for n in V3_LEAN if n in before and n in after and before[n] != after[n]]
    missing = [n for n in V3_LEAN if n not in before]
    rows.append(('V3.edited', len(edited), 'MEASURED:' + (','.join(edited) or '-')))
    rows.append(('V3.central.missingAtBase', len(missing), 'MEASURED:' + (','.join(missing) or '-')))
    added = [n for n in after if n not in before]
    rows.append(('V3.added', len(added), 'BESIDE'))
    other = [n for n in after if n in before and before[n] != after[n] and n not in V3_LEAN]
    rows.append(('V3.otherEdited', len(other), 'BESIDE'))
    return rows


# amend-15 (W3 on layer L1): the four CENTRAL-DEFINITION CATEGORIES of OBJECT-L1, by the Lean names fixed in amend-15 BEFORE
# either arm's extension commit. A category is EDITED iff one of its declarations exists at BOTH shas with different text.
# The count is the number of CATEGORIES edited (0-4), never the number of blocks. Additions are reported beside.
W3_L1 = {'syntax': ('Ty', 'Atom', 'Tm'), 'step': ('Atom.eval', 'Atom.evalL', 'Step'),
         'typing': ('HasTypeA', 'HasTypeL', 'HasType'), 'den': ('head', 'Head.run', 'Φ', 'den')}


MODS = r'(?:(?:noncomputable|private|protected|partial|unsafe)\s+)*'


def lean_decls_mod(text):
    """lean_decls, but a declaration MODIFIER (noncomputable, private, ...) starts a block instead of gluing the declaration
    onto the block before it. Local to W3 on L1: the shared `blocks` is left as it is, so no recorded router count moves."""
    text = re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', text)
    kw = r'(?:theorem|lemma|def|structure|inductive|instance|abbrev)'
    starts = [m.start() for m in re.finditer(r'^(?:@\[[^\]]*\]\s*)?' + MODS + kw + r'\b', text, re.M)] + [len(text)]
    out = {}
    for a, b in zip(starts, starts[1:]):
        blk = text[a:b]
        m = re.match(r'(?:@\[[^\]]*\]\s*)?' + MODS + kw + r'\s+(\S+)', blk)
        if m:
            out[m.group(1)] = re.sub(r'\s+', ' ', blk).strip()
    return out


def v3l1(repo, base, ext, prefix):
    r = subprocess.run(['git', '-C', repo, 'ls-tree', '-r', '--name-only', ext, prefix], capture_output=True, text=True)
    paths = [x for x in r.stdout.split() if x.endswith('.lean')]
    if not paths:
        return [('W3.categories', 0, 'EMPTY')]
    before, after = {}, {}
    for p in paths:
        b, a = git_show(repo, base, p), git_show(repo, ext, p)
        if b is not None:
            before.update(lean_decls_mod(b))
        if a is not None:
            after.update(lean_decls_mod(a))
    names = [(cat, n) for cat, ns in W3_L1.items() for n in ns]
    edited = [(cat, n) for cat, n in names if n in before and n in after and before[n] != after[n]]
    cats = sorted(set(cat for cat, n in edited))
    # a name is required at base only if the category has no other name there (Head.run / Atom.evalL may not exist in an arm)
    missing = [cat for cat, ns in W3_L1.items() if not any(n in before for n in ns)]
    added = [n for n in after if n not in before]
    central = set(n for _, n in names)
    other = [n for n in after if n in before and before[n] != after[n] and n not in central]
    return [('W3.categories', len(cats), 'MEASURED:' + (','.join(cats) or '-')),
            ('W3.blocksEdited', len(edited), 'BESIDE:' + (','.join(n for _, n in edited) or '-')),
            ('W3.central.missingAtBase', len(missing), 'MEASURED:' + (','.join(missing) or '-')),
            ('W3.added', len(added), 'BESIDE'), ('W3.otherEdited', len(other), 'BESIDE')]


# layer L1, the MetaPRL side (vir's queue row 99; amend-13 W1, amend-14's file rule). Read from a vir-metaprl checkout at the
# arm's sha (FINDINGS M-F6: at or after EVERY soundness repair, by ancestry; M-F5's e0f16ac71 alone is not enough). W1 = prims in virl1_* theories ALONE; itt_bar* is the
# PARTIALITY THEORY column (NOT-AT-PIN), printed beside and never summed into W1. Groundedness comes from MetaPRL's check_all,
# which no file records: it stays the arm's QUOTED figure.
PRIM_RE = re.compile(r'^\s*prim(?:_rw)?\s', re.M)


def strip_ml_comments(t):
    # OCaml comments NEST; a commented-out prim or interactive is not a rule (ARM29: virl1_hoas_lang carries 4 commented
    # interactives). Newlines inside a comment are KEPT so the line structure (and ^-anchored regexes) survive.
    out, depth, i, n = [], 0, 0, len(t)
    while i < n:
        if t.startswith('(*', i):
            depth += 1; i += 2; continue
        if depth and t.startswith('*)', i):
            depth -= 1; i += 2; continue
        if depth == 0 or t[i] == '\n':
            out.append(t[i])
        i += 1
    return ''.join(out)


def metaprll1(d):
    root = os.path.join(d, 'vir-metaprl', 'theories', 'vir')
    if not os.path.isdir(root):
        return [('L1M.root', 0, 'EMPTY')]
    w1 = part = inter = 0; nf = 0; per = []
    for f in sorted(os.listdir(root)):
        if f.startswith('virl1_') and f.endswith('.ml'):
            t = strip_ml_comments(read(os.path.join(root, f))); n = len(PRIM_RE.findall(t)); nf += 1
            w1 += n; inter += len(re.findall(r'^\s*interactive(?:_rw)?\s', t, re.M)); per.append('%s=%d' % (f[:-3], n))
        elif f.startswith('itt_bar') and f.endswith('.ml'):
            part += len(PRIM_RE.findall(strip_ml_comments(read(os.path.join(root, f)))))
    bd, rv, bs, bper = metaprll1_binders(root)
    fx, fk2, fper = 0, 0, []
    for f in sorted(os.listdir(root)):
        if f.startswith('virl1_') and f.endswith('.prla'):
            n = len(FIXI_RE.findall(read(os.path.join(root, f))))
            fx += n; fk2 += n if f == 'virl1_k2.prla' else 0
            if n:
                fper.append('%s=%d' % (f[:-5], n))
    rows = [('L1M.files', nf, 'MEASURED'), ('L1M.W1', w1, 'MEASURED:' + (','.join(per) or '-')),
            ('L1M.binder', bd, 'MEASURED:LOWER-BOUND(named ops only):' + (','.join(bper) or '-')),
            ('L1M.binder.revived', rv, 'BESIDE:virl1_hoas_lang'), ('L1M.binder.substOnly', bs, 'BESIDE:subst{ alone'),
            ('L1M.fix', fx, 'MEASURED:fix_intro in virl1_*.prla:' + (','.join(fper) or '-')),
            ('L1M.fixK2', fk2, 'MEASURED:virl1_k2 (fix_intro IS fixpoint induction: the W6 leastness use)'),
            ('L1M.PARTIALITY', part, 'BESIDE:NOT-AT-PIN'), ('L1M.interactive', inter, 'MEASURED'),
            ('L1M.grounded', 0, 'Q:check_all')]
    return rows + metaprll1_pin_prims(os.path.join(d, 'vir-metaprl')) + metaprll1_floor(os.path.join(d, 'vir-metaprl'))


# W1b's PIN figure (ARM31): prims READ AT L1M_PIN from git objects, in the reflection dirs the pin BUILDS (reflection/MetaprlInfo's
# DIRS, read at the pin: obsolete/ and obsolete_flat/ are present and unbuilt, so not framework, amend-13) and the integer theory. These are TREE figures, an upper reading of what L1 rests on;
# the arm's own closure figure (reflection 23, RESULTS-5) is quoted beside. Lean's side is L1.audit's standard three.
L1M_INT = ('theories/itt/core/itt_int_base.ml', 'theories/itt/core/itt_int_ext.ml')


def metaprll1_pin_prims(repo):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    ls = g('ls-tree', '-r', '--name-only', L1M_PIN, '--', 'theories/itt')
    if ls.returncode != 0:
        return [('L1M.pinReflection', 0, 'EMPTY:pin-unreadable'), ('L1M.pinInt', 0, 'EMPTY:pin-unreadable')]
    info = g('show', L1M_PIN + ':theories/itt/reflection/MetaprlInfo').stdout
    m = re.search(r'DIRS\[\]\s*=\s*\n((?:[ \t]+\S.*\n|#.*\n)+)', info)
    built = [x.strip() for x in (m.group(1).splitlines() if m else []) if x.strip() and not x.strip().startswith('#')]
    refl = intg = 0
    for p in ls.stdout.split():
        if not p.endswith('.ml'):
            continue
        if p.startswith('theories/itt/reflection/'):
            if p.split('/')[3] in built:
                refl += len(PRIM_RE.findall(strip_ml_comments(g('show', L1M_PIN + ':' + p).stdout)))
        elif p in L1M_INT:
            intg += len(PRIM_RE.findall(strip_ml_comments(g('show', L1M_PIN + ':' + p).stdout)))
    return [('L1M.pinReflection', refl, 'MEASURED:AT-PIN:tree'), ('L1M.pinInt', intg, 'MEASURED:AT-PIN')]


# W2b at L1, MetaPRL (ARM30): a BINDER LEMMA is a rule in virl1_* whose STATEMENT (the .ml text; proofs live in .prla)
# applies one of amend-11's NAMED reflection binder operators as op{...}. amend-11's "and siblings" was never enumerated, so
# this is a LOWER BOUND; virl1_hoas_lang (Lang{sop}, REVIVED under amend-13) is printed beside as its own sub-column.
FIXI_RE = re.compile(r'(?<![A-Za-z0-9_])fix_intro(?![A-Za-z0-9_])')
MPL_BINDER_RE = re.compile(r"(?<![A-Za-z0-9_'])(subst|bind|bdepth|var)\{")
MPL_ITEM_RE = re.compile(r'^[ \t]*(?=(?:interactive|interactive_rw|prim|prim_rw|define|declare|dform|let|doc|extends|open|val|topval)\b)', re.M)
MPL_RULE_RE = re.compile(r'^interactive(?:_rw)?\s+(\S+)')


def metaprll1_binders(root):
    tot = rev = sub = 0; per = []
    for f in sorted(os.listdir(root)):
        if not (f.startswith('virl1_') and f.endswith('.ml')):
            continue
        n = 0
        for blk in MPL_ITEM_RE.split(strip_ml_comments(read(os.path.join(root, f)))):
            if MPL_RULE_RE.match(blk) and MPL_BINDER_RE.search(blk):
                n += 1
                sub += 1 if re.search(r"(?<![A-Za-z0-9_'])subst\{", blk) else 0
        tot += n
        if f == 'virl1_hoas_lang.ml':
            rev = n
        if n:
            per.append('%s=%d' % (f[:-3], n))
    return tot, rev, sub, per


# W3 on L1, MetaPRL (ARM33; vir's queue row 98). The category map is the MetaPRL arm's OWN declaration (bus 2026-11-03 06:38,
# before any extension commit): by declaration, never by file alone. A central item is a define/declare in the files below,
# keyed by the TERM it defines; the Σ instance and the K programs are not central. The arm's stated alternative (interp, pty,
# pty1 as central, which it says reads W3 (i) as 2) is printed beside as W3M.categories.altCentral.
W3_L1M_FILES = {'virl1_sig': 'syntax', 'virl1_syntax': 'syntax', 'virl1_eval': 'step', 'virl1_step': 'step',
                'virl1_typing': 'typing', 'virl1_den': 'den'}
W3_L1M_SIGMA = re.compile(r'^(?:l1_(?:add|sub|mul|lt|le|eq|and|or|not)|(?:add|sub|mul|lt|le|eq|and|or|not)_op|sig1|interp|pty|pty1)$')
W3_L1M_ALT = re.compile(r'^(?:interp|pty|pty1)$')
W3_L1M_PROG = re.compile(r'^(?:lit\d+|k\d+)$')
MPL_DEF_RE = re.compile(r"^(?:declare\s+([A-Za-z_][A-Za-z0-9_]*)|define\s+\S+\s*:\s*([A-Za-z_][A-Za-z0-9_]*))")


def mpl_items(t):
    out = {}
    for blk in MPL_ITEM_RE.split(t):
        m = MPL_DEF_RE.match(blk)
        if m:
            out[m.group(1) or m.group(2)] = ' '.join(blk.split())
    return out


def v3l1m(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    def at(sha):
        items, cats = {}, {}
        for f, cat in W3_L1M_FILES.items():
            path = 'theories/vir/%s.ml' % f
            r = g('show', sha + ':' + path)
            if r.returncode != 0:
                continue
            t = strip_ml_comments(g('show', sha + ':' + path).stdout)
            for k, v in mpl_items(t).items():
                items[k] = v; cats[k] = cat
        return items, cats
    b, bc = at(base)
    a, ac = at(ext)
    empty = not b
    edited = [k for k in b if k in a and b[k] != a[k] and not W3_L1M_PROG.match(k)]
    central = [k for k in edited if not W3_L1M_SIGMA.match(k)]
    alt = [k for k in edited if not W3_L1M_SIGMA.match(k) or W3_L1M_ALT.match(k)]
    cats = sorted(set(bc[k] for k in central)); altc = sorted(set(bc[k] for k in alt))
    added = [k for k in a if k not in b]
    # W3b (ARM34): rules over EVERY theories/vir/*.ml, and the stored-proof archives changed, beside the count
    def rules_at(sha):
        out = {}
        for p in g('ls-tree', '--name-only', sha, 'theories/vir/').stdout.split():
            if not p.endswith('.ml'):
                continue
            rt = strip_ml_comments(g('show', sha + ':' + p).stdout)
            for blk in MPL_ITEM_RE.split(rt):
                m = re.match(r'(?:interactive|prim)(?:_rw)?\s+(\S+)', blk)
                if m:
                    out[p + ':' + m.group(1)] = ' '.join(blk.split())
        return out
    rb, ra = rules_at(base), rules_at(ext)
    redit = [k for k in rb if k in ra and rb[k] != ra[k]]
    radd = [k for k in ra if k not in rb]
    prla = [p for p in g('diff', '--name-only', base, ext, '--', 'theories/vir').stdout.split() if p.endswith('.prla')]
    w3b = [('W3M.rulesEdited', len(redit), 'BESIDE:W3b'), ('W3M.rulesAdded', len(radd), 'BESIDE:W3b'),
           ('W3M.prlaChanged', len(prla), 'BESIDE:W3b:stored-proof archives')]
    if empty:
        return [('W3M.categories', 0, 'EMPTY:no-central-file-at-base')] + w3b
    return [('W3M.categories', len(cats), 'MEASURED:' + (','.join(cats) or '-')),
            ('W3M.rulesEdited', len(redit), 'BESIDE:W3b'), ('W3M.rulesAdded', len(radd), 'BESIDE:W3b'),
            ('W3M.prlaChanged', len(prla), 'BESIDE:W3b:stored-proof archives'),
            ('W3M.itemsEdited', len(central), 'BESIDE:' + (','.join(sorted(central)) or '-')),
            ('W3M.categories.altCentral', len(altc), 'BESIDE:interp/pty/pty1 read as central:' + (','.join(altc) or '-')),
            ('W3M.sigmaEdited', len([k for k in edited if W3_L1M_SIGMA.match(k)]), 'BESIDE'),
            ('W3M.added', len(added), 'BESIDE:' + (','.join(sorted(added)) or '-'))]


# FINDINGS M-F6: the floor is every soundness repair, by ANCESTRY, never by a date or a single sha. A checkout missing one
# reads VOID on its floor row (an inconsistent theory proves every row). FRAMEWORK EDITS = files under theories/ outside
# theories/vir that differ from the pinned release: counted beside W1b, never in W1, and listed so each can be read.
L1M_PIN = os.environ.get('VIR_L1M_PIN', 'fb8e715')
L1M_FLOOR = os.environ.get('VIR_L1M_FLOOR', 'e0f16ac71,40a89d4fc,1b209a393,07d3b4537,80fca4bec').split(',')


def metaprll1_floor(repo):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    if g('rev-parse', '--git-dir').returncode != 0:
        return [('L1M.floorMissing', len(L1M_FLOOR), 'VOID:not-a-git-checkout'), ('L1M.frameworkEdits', 0, 'EMPTY')]
    miss = [s for s in L1M_FLOOR if g('merge-base', '--is-ancestor', s, 'HEAD').returncode != 0]
    r = g('diff', '--name-only', L1M_PIN, 'HEAD', '--', 'theories', ':!theories/vir')
    if r.returncode != 0:
        return [('L1M.floorMissing', len(miss), 'VOID:' + ','.join(miss) if miss else 'MEASURED'),
                ('L1M.frameworkEdits', 0, 'EMPTY:pin-unreadable')]
    fe = r.stdout.split()
    return [('L1M.floorMissing', len(miss), ('VOID:' + ','.join(miss)) if miss else 'MEASURED'),
            ('L1M.frameworkEdits', len(fe), 'BESIDE:' + (','.join(fe) or '-'))]


# W8 at L2 (amend-13 W8, amend-16 Y2 draft; vir's queue row 104): how many L1 DEFINITIONS (def / inductive / structure /
# instance / abbrev, any modifier) differ between the arm's L1-closed sha (base) and its L2-closed sha (ext), over the files
# under prefix that exist at BASE. A vanished definition is an edit. A theorem edit is printed BESIDE, never in W8. New files
# are L2's own and are counted beside.
ISTHM = re.compile(r'(?:@\[[^\]]*\]\s*)?' + MODS + r'(?:theorem|lemma)\b')


# amend-19 on the MetaPRL arm (ARM40; vir's queue row 136). DIR is a clone of the arm's vir-l1 tree; --base the L1-closed sha,
# --ext the sha the arm named for its rule. Everything is read from git objects at those two shas.
# A .prla is a hash-consed term DAG (P params · O ops · T terms · B bterms; N lines name each local op). A stored proof step is
# Summary!ext_rule[text]{status; goal; subgoals; extras} (MetaPRL tactics/proof/proof_term_boot.ml, HeadRule): the
# DERIVATION is the text plus its SUBGOALS' derivations; EXTRAS are subtrees kept from earlier refinements that no longer
# match a subgoal, so they are NOT the proof and are printed beside (INDM.extras.*). C5 is whitespace tokens of step texts,
# with multiplicity over the tree (a shared DAG node used twice is two steps).
IND_M_U, IND_M_S = 'l1_op_induction', 'l1_induction'
PRLA_RULES = ('Summary!rule', 'Summary!rewrite', 'Summary!cond_rewrite')


def prla_rules(text):
    P, O, T, B, N = {}, {}, {}, {}, {}
    for ln in text.splitlines():
        f = ln.split('\t')
        if len(f) < 3:
            continue
        if f[0].startswith('N') and len(f[0]) > 1:
            N[f[1]] = f[0][1:]
        elif f[0] in ('P', 'O', 'T', 'B'):
            {'P': P, 'O': O, 'T': T, 'B': B}[f[0]][f[1]] = f[2] if f[0] == 'P' else f[2].split(' ')
    def sval(pid):
        m = re.fullmatch(r'String (?:"(.*)"|(\S+))', P.get(pid, ''))
        return (m.group(1) if m.group(1) is not None else m.group(2)) if m else None
    term = lambda b: B[b][-1] if b in B else b
    opn = lambda t: N.get(O.get(T[t][0], [''])[0], '') if t in T else ''
    def xlist(t):
        out = []
        while opn(t) == 'Perv!xcons':
            out.append(term(T[t][1])); t = term(T[t][2])
        return out
    memo = {}
    def proof(t):   # (steps, tokens, extraSteps, extraTokens, texts)
        if t in memo:
            return memo[t]
        o = opn(t); k = [term(b) for b in T.get(t, [''])[1:]]
        s = w = xs = xw = 0; tx = []
        if o == 'Summary!ext_rule':
            txt = sval(O[T[t][0]][1]) or ''
            s, w, tx = 1, len(txt.split()), [txt]
            for c in xlist(k[2]):
                a = proof(c); s += a[0]; w += a[1]; xs += a[2]; xw += a[3]; tx += a[4]
            for c in xlist(k[3]):
                a = proof(c); xs += a[0] + a[2]; xw += a[1] + a[3]  # EXTRAS
        elif o == 'Summary!compose':
            for c in [k[0]] + xlist(k[1]):
                a = proof(c); s += a[0]; w += a[1]; xs += a[2]; xw += a[3]; tx += a[4]
            for c in xlist(k[2]):
                a = proof(c); xs += a[0] + a[2]; xw += a[1] + a[3]
        elif o == 'Summary!wrapped':
            s, w, xs, xw, tx = proof(k[1])
        memo[t] = (s, w, xs, xw, tx)
        return memo[t]
    def first_extract(t, depth=0):
        if opn(t) in ('Summary!ext_rule', 'Summary!compose', 'Summary!wrapped'):
            return t
        for b in T.get(t, [''])[1:]:
            r = first_extract(term(b), depth + 1) if depth < 64 else None
            if r:
                return r
        return None
    out = {}
    for tid, row in T.items():
        op = O.get(row[0], [''])
        if N.get(op[0], '') in PRLA_RULES and len(op) > 1:
            e = first_extract(tid)
            out[sval(op[1])] = proof(e) if e else (0, 0, 0, 0, [])
    return out


def ind_shapes(sig):
    """L1's operator list (core_ops + sig1's three lists) and each operator's arity SHAPE (binders per slot)."""
    shape = {}
    for name, body in re.findall(r'define\s+unfold_(\w+)\s*:\s*\1\s*<-->\s*operator\[\(l1_\w+(?:\{([^}]*)\})?\):op\]', sig):
        shape[name] = tuple(len(sl.split('.')[0].split(',')) if '.' in sl else 0 for sl in body.split(';')) if body else ()
    lst = []
    for d in ('core_ops', 'sig1'):
        m = re.search(r'define\s+unfold_%s\s*:\s*%s\s*<-->([\s\S]*?)(?=\n\S|\Z)' % (d, d), sig)
        lst += re.findall(r'\b(\w+_op)\b', m.group(1)) if m else []
    return {n: shape.get(n) for n in lst}


def indm(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    if not base or not ext or g('cat-file', '-e', ext + '^{commit}').returncode != 0:
        return [('INDM.src', 0, 'EMPTY')]
    ls = lambda sha: set(g('ls-tree', '--name-only', sha, 'theories/vir/').stdout.split())
    lb, le = ls(base), ls(ext)
    new = sorted(p for p in le - lb)
    def items(sha, p):
        t = strip_ml_comments(g('show', sha + ':' + p).stdout); out = {}
        for blk in MPL_ITEM_RE.split(t):
            m = re.match(r'(interactive|prim|define|declare)(?:_rw)?\s+(\S+)', blk)
            if m:
                out[m.group(1)[0] + ':' + m.group(2)] = ' '.join(blk.split())
        return out
    redit = dedit = 0
    for p in sorted(lb & le):
        if p.endswith('.ml'):
            b, a = items(base, p), items(ext, p)
            for k in b:
                if k in a and b[k] != a[k]:
                    if k[0] in 'ip':
                        redit += 1
                    else:
                        dedit += 1
                elif k not in a:
                    redit += 1
    prla = [p for p in g('diff', '--name-only', base, ext, '--', 'theories/vir').stdout.split() if p.endswith('.prla') and p in lb]
    fw = [p for p in g('diff', '--name-only', base, ext, '--', 'theories', ':!theories/vir').stdout.split()]
    nprim = sum(len(PRIM_RE.findall(strip_ml_comments(g('show', ext + ':' + p).stdout))) for p in new if p.endswith('.ml'))
    rows = [('INDM.newFiles', len(new), 'BESIDE:' + (','.join(os.path.basename(p) for p in new) or '-')),
            ('INDM.I1.rulesEdited', redit, 'MEASURED:pre-existing theories/vir/*.ml, rules edited or removed (comments stripped)'),
            ('INDM.I1.defsEdited', dedit, 'MEASURED'), ('INDM.I1.prlaChanged', len(prla), 'MEASURED:' + (','.join(os.path.basename(p) for p in prla) or '-')),
            ('INDM.I2.newPrims', nprim, 'MEASURED:prim/prim_rw in new files'),
            ('INDM.I2.frameworkFiles', len(fw), 'MEASURED:theories/ outside vir changed:' + (','.join(fw) or '-')),
            ('INDM.I2.grounded', 0, 'Q:the arm\'s REPLAY post (status_all, fresh session)')]
    sh = ind_shapes(g('show', base + ':theories/vir/virl1_sig.ml').stdout)
    shapes = {s for s in sh.values() if s is not None}
    unpack, cov, unames = 0, set(), []
    for p in new:
        if not p.endswith('.ml'):
            continue
        for blk in MPL_ITEM_RE.split(strip_ml_comments(g('show', ext + ':' + p).stdout)):
            if not re.match(r'interactive\s', blk):
                continue
            m = re.search(r"compatible_shapes\{'\w+;\s*((?:\d+\s*::\s*)*nil)\s*;", blk)
            if m:
                unpack += 1; cov.add(tuple(int(x) for x in re.findall(r'\d+', m.group(1))))
                unames.append(re.match(r'interactive\s+(\S+)', blk).group(1))
    rows += [('INDM.I4a.operators', len(sh), 'MEASURED:core_ops + sig1 at base' + ('' if None not in sh.values() else ':UNSHAPED-OP')),
             ('INDM.I4a.arityShapes', len(shapes), 'MEASURED:' + ' '.join('[' + ','.join(map(str, s)) + ']' for s in sorted(shapes))),
             ('INDM.I4a.unpackLemmas', unpack, 'MEASURED:new rules with a literal compatible_shapes premise'),
             ('INDM.I4a.shapesCovered', len(cov & shapes), 'BESIDE:' + ('ALL' if cov == shapes else 'missing ' + str(sorted(shapes - cov)) + ' extra ' + str(sorted(cov - shapes))))]
    R = {}
    for p in new:
        if p.endswith('.prla'):
            R.update(prla_rules(g('show', ext + ':' + p).stdout))
    def uses(n):
        t = ' '.join(R[n][4])
        return {m for m in R if m != n and re.search(r"(?<![A-Za-z0-9_'])%s(?![A-Za-z0-9_'])" % re.escape(m), t)}
    def clos(n):
        seen, todo = set(), [n] if n in R else []
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x); todo += list(uses(x))
        return seen
    U = clos(IND_M_U); S = clos(IND_M_S) - U
    tok = lambda ns: sum(R[n][1] for n in ns)
    stage = lambda n: 'U' if n in U else 'S' if n in S else '?'
    rows += [('INDM.I4a.unpack.U', len([n for n in unames if n in U]), 'BESIDE:' + (','.join(n for n in unames if n in U) or '-')),
             ('INDM.I4a.unpack.notU', len([n for n in unames if n not in U]), 'BESIDE:' + (','.join('%s(%s)' % (n, stage(n)) for n in unames if n not in U) or '-'))]
    rows += [('INDM.rules', len(R), 'MEASURED:rules with a stored proof in new .prla'),
             ('INDM.I4b.C5tok', tok(R), 'MEASURED:whitespace tokens, every new rule, subgoal tree'),
             ('INDM.I4b.C5steps', sum(R[n][0] for n in R), 'MEASURED'),
             ('INDM.I5.U.rules', len(U), 'MEASURED:closure of %s by name in its derivation' % IND_M_U),
             ('INDM.I5.U.C5tok', tok(U), 'MEASURED'),
             ('INDM.I5.S.rules', len(S), 'MEASURED:closure of %s minus U' % IND_M_S),
             ('INDM.I5.S.C5tok', tok(S), 'MEASURED'),
             ('INDM.I5.neither', len(set(R) - U - S), 'BESIDE:' + (','.join(sorted(set(R) - U - S)) or '-')),
             ('INDM.top.' + IND_M_U, R.get(IND_M_U, (0, 0))[1], 'BESIDE'), ('INDM.top.' + IND_M_S, R.get(IND_M_S, (0, 0))[1], 'BESIDE'),
             ('INDM.extras.steps', sum(R[n][2] for n in R), 'BESIDE:stale subtrees, NOT the proof'),
             ('INDM.extras.C5tok', sum(R[n][3] for n in R), 'BESIDE:stale subtrees, NOT the proof')]
    lc = os.environ.get('VIR_IND_LEAN', os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'l1', 'out', 'counts-ind.tsv'))
    lt = next((int(f[2]) for f in (l.split('\t') for l in (read(lc).splitlines() if os.path.isfile(lc) else [])) if len(f) > 2 and f[1] == 'IND.I3.proofTokens'), 0)
    rows.append(('INDM.I4b.ratioX100', tok(R) * 100 // lt if lt else 0, ('MEASURED:vs Lean IND.I3.proofTokens %d' % lt) if lt else 'EMPTY:no Lean counts'))
    return rows


def mpl_refs(n, text, names):
    """The rule names a derivation's text names, as whole identifiers (ARM41: `ty_rx_note` does not name `ty_r`)."""
    return {m for m in names if m != n and re.search(r"(?<![A-Za-z0-9_'])%s(?![A-Za-z0-9_'])" % re.escape(m), text)}  # REFS


# The MetaPRL L2 column (ARM41; vir's queue rows 122/134). DIR is a clone of the arm's tree, --base its L1-closed sha
# (ec912bd80), --ext the sha it names when it posts L2 CLOSED. Its DECLARATIONS-L2-METAPRL D0 fixes the reading: every L2
# module is `virl2_*`, ⊢₂ lives in `virl2_typing`, the frame rule is `triple_frame` (D6), and partiality's framework file
# `itt_bar_list` sits beside Y1 (its D1), never in it.
L2M_FRAME, L2M_TYPING = 'triple_frame', 'virl2_typing'
L2M_CARVE = ('wfs2', 'isNum2')  # D8 at mojave 9065db501
L2M_SCOPE = ('scoped2', 'scoped')  # D9 (mojave @97,494,337): the name as committed is re-read at D9's sha
L2M_IFAULT = ('is_ifault', 'ifault2')  # D10 (mojave @98,646,216, ruled (a) @98,653,117): the let congruence; ifault_op is unchanged and NOT read; ifault2 is D10's support term at mojave 517d086da (ARM45)


def metaprll2(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    if not base or not ext or g('cat-file', '-e', ext + '^{commit}').returncode != 0:
        return [('L2M.src', 0, 'EMPTY')]
    ls = lambda sha: set(g('ls-tree', '--name-only', sha, 'theories/vir/').stdout.split())
    lb, le = ls(base), ls(ext)
    show = lambda sha, p: strip_ml_comments(g('show', sha + ':' + p).stdout)
    l2 = sorted(p for p in le if os.path.basename(p).startswith('virl2_') and p.endswith('.ml'))
    prims = sum(len(PRIM_RE.findall(show(ext, p))) for p in l2)
    fw = [p for p in sorted(le) if os.path.basename(p).startswith('itt_bar') and p.endswith('.ml')
          and (p not in lb or show(base, p) != show(ext, p))]
    # Y1's FIGURE counts a framework prim as VIR-SPECIFIC when its OWN TEXT names a term that a virl1_*/virl2_* module defines or
    # declares (the CONTENT test, mojave 2026-11-04 00:50 fork (B), adopted by vir). It replaced an `extends Virl2_` test, which
    # read the name a file IMPORTS rather than what the prim is OVER (a label, not the instrument). Generic prims stay BESIDE.
    vterms = set()
    for p in le:
        b = os.path.basename(p)
        if (b.startswith('virl1_') or b.startswith('virl2_')) and b.endswith('.ml'):
            vterms |= set(re.findall(r"^(?:define\s+unfold_|declare\s+)([A-Za-z_][A-Za-z0-9_]*)", show(ext, p), re.M))
    vre = re.compile(r"(?<![A-Za-z0-9_'])(?:%s)(?![A-Za-z0-9_'])" % '|'.join(map(re.escape, sorted(vterms)))) if vterms else None
    fwp = vdp = 0; vnames = []
    MLI_RULE = re.compile(r'^[ \t]*(?=(?:rule|prim|rewrite|val|topval|declare|define|extends|open|doc|dform)\b)', re.M)
    for p in fw:
        # the prim's OWN TEXT is its .ml block AND its .mli declaration (`rule <name>`); sixth pass 2026-11-04: an .mli
        # still naming Store while the .ml was restated, invisible to an .ml-only reader
        mli = {}
        if p[:-3] + '.mli' in le:
            for b2 in MLI_RULE.split(show(ext, p[:-3] + '.mli')):
                m2 = re.match(r'\s*(?:rule|prim)\s+(\S+)', b2)
                if m2:
                    mli[m2.group(1)] = b2
        for blk in MPL_ITEM_RE.split(show(ext, p)):
            if PRIM_RE.match(blk):
                blk = blk + '\n' + mli.get(re.match(r'\s*prim(?:_rw)?\s+(\S+)', blk).group(1), '')
                if vre and vre.search(blk):
                    vdp += 1; vnames.append(re.match(r'\s*prim(?:_rw)?\s+(\S+)', blk).group(1))
                else:
                    fwp += 1
    def items(sha, p):
        out = {}
        for blk in MPL_ITEM_RE.split(show(sha, p)):
            m = re.match(r'(interactive|prim|define|declare)(?:_rw)?\s+(\S+)', blk)
            if m:
                out[m.group(1)[0] + ':' + m.group(2)] = ' '.join(blk.split())
        return out
    redit = dedit = 0
    for p in sorted(lb & le):
        if os.path.basename(p).startswith('virl1_') and p.endswith('.ml'):
            b, a = items(base, p), items(ext, p)
            for k in b:
                if k not in a or b[k] != a[k]:
                    if k[0] in 'ip':
                        redit += 1
                    else:
                        dedit += 1
    newl1 = sorted(os.path.basename(p) for p in le - lb if os.path.basename(p).startswith('virl1_') and p.endswith('.ml'))
    # TRUSTED BASE (vir's queue row 145): the prims L2 RESTS ON are those of every non-virl theories/vir module in the `extends`
    # closure of the virl2_* modules (.ml and .mli), CHANGED OR NOT since base. A file unchanged since L1 but newly in L2's
    # ancestry (Itt_bar_bset via CONS clause 3 (ii)) is invisible to the added-or-changed row above.
    def ext_of(p):
        t = show(ext, p) + '\n' + (show(ext, p[:-3] + '.mli') if p[:-3] + '.mli' in le else '')
        return ['theories/vir/' + m[0].lower() + m[1:] + '.ml' for m in re.findall(r'^extends\s+([A-Z][A-Za-z0-9_]*)', t, re.M)]
    seen, todo = set(), list(l2)
    while todo:
        x = todo.pop()
        if x in seen or x not in le:
            continue
        seen.add(x); todo += ext_of(x)
    tb = sorted(p for p in seen if not re.match(r'virl[12]_', os.path.basename(p)))
    tbp = [(os.path.basename(p)[:-3], len(PRIM_RE.findall(show(ext, p)))) for p in tb]
    rows = [('L2M.files', len(l2), 'MEASURED:virl2_*.ml at ext'),
            ('L2M.trustedBase.files', len(tb), 'MEASURED:non-virl theories/vir modules in the extends closure of virl2_*'),
            ('L2M.trustedBase.prims', sum(n for _, n in tbp), 'MEASURED:' + (','.join('%s=%d' % x for x in tbp) or '-') + ':LIMIT theories/itt release prims not included (L1M.pinReflection)'),
            ('L2M.Y1.prims', prims, 'MEASURED:prim/prim_rw in virl2_*, comments stripped'),
            ('L2M.Y1.frameworkPrims', fwp, 'BESIDE:generic prims in itt_bar* added or changed since base:' + (','.join(os.path.basename(p) for p in fw) or '-')),
            ('L2M.Y1.virDependentPrims', vdp, 'MEASURED:framework prims whose text names a virl1_/virl2_ term:' + (','.join(vnames) or '-')),
            ('L2M.Y1.primFigure', prims + vdp, 'MEASURED:Y1 figure = virl2_* prims + VIR-dependent framework prims'),
            ('L2M.Y2.defsEdited', dedit, 'MEASURED:virl1_* at base vs ext'), ('L2M.Y2.rulesEdited', redit, 'BESIDE'),
            ('L2M.Y2.newL1Files', len(newl1), 'BESIDE:' + (','.join(newl1) or '-'))]
    # keyed MODULE:NAME — a rule name may recur across modules (two of virl2_rules' do), and a bare-name key drops one
    R, mod, byname = {}, {}, {}
    for p in sorted(le):
        b = os.path.basename(p)
        if b.startswith('virl2_') and b.endswith('.prla'):
            for n, v in prla_rules(g('show', ext + ':' + p).stdout).items():
                k = b[:-5] + ':' + n
                R[k] = v; mod[k] = b[:-5]; byname.setdefault(n, set()).add(k)
    names = set(byname)
    # the reference graph, read ONCE (vir's queue row 153: per-rule regex over every name took ~55 min on 934 rules). A name made
    # only of identifier characters is found as a whole token, which is what mpl_refs' boundary regex means; any other name
    # keeps the regex.
    plain = {m for m in names if re.fullmatch(r"[A-Za-z0-9_']+", m)}
    odd = names - plain
    refs = {}
    for x in R:
        n, text = x.split(':', 1)[1], ' '.join(R[x][4])
        refs[x] = ((set(re.findall(r"[A-Za-z0-9_']+", text)) & plain) | mpl_refs(n, text, odd)) - {n}  # REFS2
    def clos(k0):
        seen, todo = set(), [k0] if k0 in R else []
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                for n in refs[x]:
                    todo += list(byname[n])
        return seen
    typing = {k for k in R if mod[k] == L2M_TYPING}
    fk = sorted(byname.get(L2M_FRAME, ()))
    fc = clos(fk[0]) if fk else set()
    ctrl = len([n for n in R if (clos(n) - {n}) & typing])
    # the STATEMENT axis: a rule applied by resolution (autoT, dT) is never NAMED, so the name closure cannot see it; its
    # goal must still mention the judgement. Typing terms = what virl2_typing defines or declares.
    stm = {}
    for p in l2:
        for blk in MPL_ITEM_RE.split(show(ext, p)):
            m = re.match(r'interactive(?:_rw)?\s+(\S+)', blk)
            if m:
                stm[os.path.basename(p)[:-3] + ':' + m.group(1)] = blk
    tt = set(re.findall(r"^(?:define\s+unfold_|declare\s+)([A-Za-z_][A-Za-z0-9_]*)", show(ext, 'theories/vir/%s.ml' % L2M_TYPING), re.M))
    has_tt = lambda n: bool(tt) and bool(re.search(r"(?<![A-Za-z0-9_'])(?:%s)\{" % '|'.join(map(re.escape, sorted(tt))), stm.get(n, '')))
    tctrl = len([k for k in stm if not k.startswith(L2M_TYPING + ':') and has_tt(k)])
    stmt = stm.get(fk[0], '') if fk else ''
    rows += [('L2M.rules', len(R), 'MEASURED:rules with a stored proof in virl2_*.prla'),
             ('L2M.Y3.frameClosure', len(fc), ('MEASURED:%s and every rule its derivation names, transitively' % L2M_FRAME + (':AMBIGUOUS %d' % len(fk) if len(fk) > 1 else '')) if fc else 'EMPTY:no %s' % L2M_FRAME),
             ('L2M.Y3.frameTyping', len(fc & typing), ('MEASURED:' if ctrl else 'VOID:name control 0, a 0 here is not a pass:') + '%s rules in the closure:' % L2M_TYPING + (','.join(sorted(fc & typing)) or '-')),
             ('L2M.Y3.control', ctrl, 'BESIDE:rules whose closure, less themselves, names a typing rule (the name reader can see one)'),
             ('L2M.Y3.frameTypingTerms', len([k for k in fc if has_tt(k)]), ('MEASURED:' if tctrl else 'VOID:term control 0:') + 'closure rules whose STATEMENT names a %s term' % L2M_TYPING),
             ('L2M.Y3.termControl', tctrl, 'BESIDE:non-typing rules whose statement names a typing term (0 = nothing outside %s consumes it yet)' % L2M_TYPING),
             ('L2M.Y3.limit', 0, 'LIMIT:a typing rule applied by resolution whose name and judgement appear in no closure statement or text is invisible to both axes'),
             ('L2M.Y4.framePremises', stmt.count('-->'), 'MEASURED:premises of %s as stated' % L2M_FRAME if stmt else 'EMPTY')]
    # GRAMMAR CARVING (vir's queue row 151, mojave's D8): the cost of carving grammar terms out of raw HOAS BTerm. Its predicates
    # are what D8 names, read by CONTENT: a rule counts iff its STATEMENT names one (the definitions, their rewrites and wf
    # rules, preservation, and any motive or hypothesis that carries one). Counted in Y5's C5 too; this line is the beside.
    # SCOPING (vir's queue row 155, mojave's D9) is the same reading over L2M_SCOPE, on its OWN sub-line so the scoping cost is
    # never read as grammar cost; a rule naming both is in both lines and named once more on carvingOverlap.
    def carve(names, pre, what):
        defs = sum(len(re.findall(r"^define\s+unfold_(?:%s)\b" % '|'.join(names), show(ext, p), re.M)) for p in l2)
        hit = lambda k: bool(re.search(r"(?<![A-Za-z0-9_'])(?:%s)\{" % '|'.join(names), stm.get(k, '')))
        rs = sorted(k for k in stm if hit(k))
        return rs, [(pre + 'Defs', defs, 'MEASURED:define unfold_ of %s in virl2_*' % '/'.join(names) if defs else 'EMPTY:no %s predicate defined' % what),
                    (pre + 'Rules', len(rs), ('MEASURED:rules whose statement names %s:' % '/'.join(names) + (','.join(rs) or '-')) if defs else 'EMPTY'),
                    (pre + 'C5tok', sum(R[k][1] for k in rs if k in R), ('BESIDE:stored-proof tokens of those rules (%d of %d stored)' % (len([k for k in rs if k in R]), len(rs))) if defs else 'EMPTY')]
    cv, crow = carve(L2M_CARVE, 'L2M.Y5.carving', 'carving')
    sv, srow = carve(L2M_SCOPE, 'L2M.Y5.scoping', 'scoping')
    # INDEX FAULT (vir's queue row 170, mojave's D10): is_ifault as departed toward OBJECT-L2 §2 (a let stuck at its head's index
    # fault is an index fault). Its own sub-line, the same reading; counted in Y5's C5 too, since it is part of triple_i.
    _, irow = carve(L2M_IFAULT, 'L2M.Y5.ifault', 'index-fault')
    ov = sorted(set(cv) & set(sv))
    rows += crow + srow + irow + [('L2M.Y5.carvingOverlap', len(ov), 'BESIDE:rules in BOTH lines (a sum of the two lines counts them twice):' + (','.join(ov) or '-'))]
    for m in sorted(set(mod.values())):
        ns = [n for n in R if mod[n] == m]
        rows.append(('L2M.C5tok.' + m, sum(R[n][1] for n in ns), 'BESIDE:%d rules; extras %d tok kept out' % (len(ns), sum(R[n][3] for n in ns))))
    rows += [('L2M.Y5', 0, 'Q:owed until the arm\'s semantic typing lands'), ('L2M.Y6', 0, 'Q:owed (M1-M5)'),
             ('L2M.Y8', 0, 'Q:owed (read at L2 CLOSED)')]
    return rows


# The MetaPRL L3 column (amend-18 Z1-Z9; vir's queue row 185). DIR is a clone of the arm's tree, --base its L2-closed sha (E3: the
# sha it named before its first virl3_* file), --ext the L3 sha it names. Its DECLARATIONS-L3-METAPRL fix the reading: every L3
# module is `virl3_*` (E1), no virl1_/virl2_ file is edited (Z1), the programs are `define`s in virl3_prog (E2), R2/R3 in
# virl3_eq, R4/R5/R8 in virl3_tri, R6 in virl3_run (planned; a split module is still virl3_*). A ROW's ROOTS are the rule names
# the arm posts for it, passed as VIR_L3M_ROOTS='R1=r1_F,r1_U;R7=r7_F7;...' (unset or a row absent => that row reads Q).
# UNITS, declared 2026-11-07 by the 39th vir head before R2-R6 and R8 exist on this arm (R1 and R7 landed at 5e5048dad):
#   a row's C5 = whitespace tokens of the stored derivation text (prla_rules, extras kept out) over its IN-LAYER CLOSURE: the
#   roots, every virl3_* rule a closure text names as a whole identifier, and every virl3_* rule declared `{| reduce |}` when a
#   closure text invokes the reduce resource (reduceC/reduceT) -- a resource use names no rule, so a name closure alone would
#   miss it. Other resources are not modelled (LIMIT, printed). Imported layers are not followed; their cites are counted.
#   Z8's proof lines = refine STEPS of the root's own stored derivation (ext_rule nodes: MetaPRL's refine unit), tokens beside.
L3M_STEP, L3M_FRAME = 'virl2_step', 'triple_frame'
L3M_TRIPLE = ('virl2_triple', 'virl2_rules')
L3M_RES_RE = re.compile(r'(?<![A-Za-z0-9_])reduce[CT](?![A-Za-z0-9_])')
# Addendum (vir's queue row 194, the 42nd head, 2026-11-08: AFTER R1/R2/R3/R7 exist on the arm, BEFORE R4 does; written after reading
# lines 1-20 of the arm's R4 plan). amend-18 Z5: "no step rule in its proof tree". Z5's primary counts step rules (step2_*) and
# the step's unfolds. A value encoder of the same module (unfold_capv) is not a step rule; the old reading stays BESIDE as
# allNames. step2_* are reduce rules, fired by resource and named by no text, so stepStated (rules in the closure stated over
# the step) is reported BESIDE: it is the only reading that sees a step taken that way.
L3M_STEP_RULE_RE = re.compile(r'^(?:step2_\w+|unfold_(?:l2step|l2iter|l2run|reach|effop))$')
L3M_STEP_STMT_RE = re.compile(r'(?<![A-Za-z0-9_])(l2step|l2iter|reach)\{')
# Addendum (vir's queue row 195, the 42nd head, 2026-11-08, before R5 exists on the arm): Z6's localityCited can match only virl2_*
# names containing "local", and at 10b8ddbab there are none. localityPop prints that population; unionStated (BESIDE) names the
# virl2_* rules in R5's closure stated over st_union{, the frame's vocabulary, for the hand read.
L3M_UNION_STMT_RE = re.compile(r'(?<![A-Za-z0-9_])st_union\{')
# Addendum (vir's queue row 187, the 40th head, 2026-11-07: AFTER R1/R2/R7 exist on the arm, BEFORE R3-R6/R8; found at the R2 dry
# read at d0a445140). (a) Z3's "cites a triple" is a cited L2 rule whose STATEMENT mentions triple{ or triple_i{ -- the Lean
# reading counts `Triple` itself, never a module. The module reading (a rule of virl2_triple/virl2_rules) stays BESIDE:
# those modules also hold iteration and wf lemmas (iter2_succ, retv0_wf, bterm0_bterm), and it read R2 at 10 on four
# non-triple names. (b) A `{| intro |}` rule is applied by autoT/dT through the intro resource and named by no text:
# L3M.<row>.C5tokIntro = the closure plus every virl3_* intro rule when a closure text invokes autoT/dT (BESIDE, an upper bound).
L3M_INTRO_RE = re.compile(r'(?<![A-Za-z0-9_])(?:autoT|dT)(?![A-Za-z0-9_])')
L3M_TRI_STMT_RE = re.compile(r'(?<![A-Za-z0-9_])triple(?:_i)?\{')


def metaprll3(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    if not base or not ext or g('cat-file', '-e', ext + '^{commit}').returncode != 0 or g('cat-file', '-e', base + '^{commit}').returncode != 0:
        return [('L3M.src', 0, 'EMPTY')]
    ls = lambda sha: set(g('ls-tree', '--name-only', sha, 'theories/vir/').stdout.split())
    lb, le = ls(base), ls(ext)
    raw = lambda sha, p: g('show', sha + ':' + p).stdout
    show = lambda sha, p: strip_ml_comments(raw(sha, p))
    bn = os.path.basename
    l3 = sorted(p for p in le if bn(p).startswith('virl3_') and p.endswith('.ml'))
    l3txt = {p: show(ext, p) for p in l3}
    rows = [('L3M.files', len(l3), 'MEASURED:virl3_*.ml at ext:' + (','.join(bn(p)[:-3] for p in l3) or '-')),
            ('L3M.prims', sum(len(PRIM_RE.findall(t)) for t in l3txt.values()), 'MEASURED:prim/prim_rw in virl3_*, comments stripped'),
            ('L3M.declares', sum(len(re.findall(r'^\s*declare\s', t, re.M)) for t in l3txt.values()), 'MEASURED:new operators in virl3_* (E1: L3 adds none)')]
    # Z1: virl1_*/virl2_* items, base vs ext (the L2M.Y2 reading), and the FILES beside (.ml/.mli/.prla bytes; a removal counts)
    def items(sha, p):
        out = {}
        for blk in MPL_ITEM_RE.split(show(sha, p)):
            m = re.match(r'(interactive|prim|define|declare)(?:_rw)?\s+(\S+)', blk)
            if m:
                out[m.group(1)[0] + ':' + m.group(2)] = ' '.join(blk.split())
        return out
    low = lambda p: re.match(r'virl[12]_', bn(p))
    redit = dedit = 0
    for p in sorted(x for x in lb if low(x) and x.endswith('.ml')):
        b, a = items(base, p), items(ext, p) if p in le else {}
        for k in b:
            if k not in a or b[k] != a[k]:
                if k[0] in 'ip':
                    redit += 1
                else:
                    dedit += 1
    fch = sorted(bn(p) for p in lb | le if low(p) and (p not in lb or p not in le or raw(base, p) != raw(ext, p)))
    rows += [('L3M.Z1.defsEdited', dedit, 'MEASURED:virl1_*/virl2_* define/declare items, base vs ext'),
             ('L3M.Z1.rulesEdited', redit, 'MEASURED:virl1_*/virl2_* interactive/prim items, base vs ext'),
             ('L3M.Z1.filesChanged', len(fch), 'BESIDE:virl1_*/virl2_* files whose bytes differ (.ml/.mli/.prla, added or removed):' + (','.join(fch) or '-'))]
    # the L3 derivations, keyed MODULE:NAME
    R, byname, reduce_rw, intro_rw = {}, {}, set(), set()
    for p in sorted(le):
        if bn(p).startswith('virl3_') and p.endswith('.prla'):
            for n, v in prla_rules(raw(ext, p)).items():
                k = bn(p)[:-5] + ':' + n
                R[k] = v; byname.setdefault(n, set()).add(k)
    for p, t in l3txt.items():
        for n in re.findall(r'^\s*interactive(?:_rw)?\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\{\|[^|]*\breduce\b[^|]*\|\}', t, re.M):
            reduce_rw |= {k for k in byname.get(n, ()) if k.startswith(bn(p)[:-3] + ':')}
        for n in re.findall(r'^\s*interactive(?:_rw)?\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\{\|[^|]*\bintro\b[^|]*\|\}', t, re.M):
            intro_rw |= {k for k in byname.get(n, ()) if k.startswith(bn(p)[:-3] + ':')}
    # rule (and unfold_) names of the imported L2 modules, by module, from their .ml
    l2names, tri_stated, step_stated, l3_step_stated, union_stated = {}, set(), set(), set(), set()
    for p in le:
        if bn(p).startswith('virl3_') and p.endswith('.ml'):
            l3_step_stated |= {bn(p)[:-3] + ':' + k[2:] for k, blk in items(ext, p).items() if k[0] in 'ip' and L3M_STEP_STMT_RE.search(blk)}
        if bn(p).startswith('virl2_') and p.endswith('.ml'):
            tri_stated |= {k[2:] for k, blk in items(ext, p).items() if k[0] in 'ip' and L3M_TRI_STMT_RE.search(blk)}
            step_stated |= {k[2:] for k, blk in items(ext, p).items() if k[0] in 'ip' and L3M_STEP_STMT_RE.search(blk)}
            union_stated |= {k[2:] for k, blk in items(ext, p).items() if k[0] in 'ip' and L3M_UNION_STMT_RE.search(blk)}
            t = show(ext, p)
            l2names[bn(p)[:-3]] = set(re.findall(r'^\s*(?:interactive|prim)(?:_rw)?\s+([A-Za-z_][A-Za-z0-9_\']*)', t, re.M)) \
                | set('unfold_' + n for n in re.findall(r'^\s*define\s+unfold_([A-Za-z_][A-Za-z0-9_\']*)', t, re.M))
    text = lambda k: ' '.join(R[k][4])
    ident = lambda k: set(re.findall(r"[A-Za-z0-9_']+", text(k)))
    def clos(roots, intro=False):
        seen, todo = set(), [k for n in roots for k in byname.get(n, ())]
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            todo += [k for n in ident(x) - {x.split(':', 1)[1]} for k in byname.get(n, ())]
            if L3M_RES_RE.search(text(x)):
                todo += sorted(reduce_rw)
            if intro and L3M_INTRO_RE.search(text(x)):
                todo += sorted(intro_rw)
        return seen
    rr = {}
    for part in [s for s in os.environ.get('VIR_L3M_ROOTS', '').split(';') if '=' in s]:
        r, ns = part.split('=', 1)
        rr[r.strip()] = [n.strip() for n in ns.split(',') if n.strip()]
    rows.append(('L3M.rules', len(R), 'MEASURED:stored derivations in virl3_*.prla'))
    rows.append(('L3M.rows.rooted', len([r for r in rr if all(n in byname for n in rr[r])]),
                 'MEASURED:rows whose every posted root has a stored derivation:' + (','.join('%s=%s' % (r, '+'.join(rr[r])) for r in sorted(rr)) or '-')))
    C = {}
    for r in sorted(rr):
        miss = [n for n in rr[r] if n not in byname]
        if miss:
            rows.append(('L3M.%s.missing' % r, len(miss), 'RED:posted root(s) with no stored derivation:' + ','.join(miss)))
            continue
        c = clos(rr[r]); C[r] = c
        rows += [('L3M.%s.C5tok' % r, sum(R[k][1] for k in c), 'MEASURED:in-layer closure, %d rules (%d by the reduce resource):LIMIT a reduce use admits EVERY virl3_* reduce rule, fired or not (an upper bound); other resources not modelled' % (len(c), len(c & reduce_rw))),
                 ('L3M.%s.C5tokIntro' % r, sum(R[k][1] for k in clos(rr[r], True)), 'BESIDE:the closure plus every virl3_* {| intro |} rule when a closure text invokes autoT/dT (%d intro rules in the layer; an upper bound)' % len(intro_rw)),
                 ('L3M.%s.rootTok' % r, sum(R[k][1] for n in rr[r] for k in byname[n]), 'BESIDE:roots only'),
                 ('L3M.%s.rootSteps' % r, sum(R[k][0] for n in rr[r] for k in byname[n]), 'BESIDE:refine steps of the roots\' own derivations')]
    # Frozen rows (vir's queue row 189, the 41st head, 2026-11-08): VIR_L3M_FROZEN='R7=<sha>;...' asserts a row's roots were not
    # touched after <sha> (the arm's declared read of Lean files, RESULTS-8 MetaPRL frame, BLINDNESS). frozenSame = 1 iff every
    # root's .ml statement and stored derivation at ext equal those at <sha>. A closure rule absent at <sha> is not an edit: a
    # reduce/intro use admits later rules, and those are read in the row's C5.
    for part in [s for s in os.environ.get('VIR_L3M_FROZEN', '').split(';') if '=' in s]:
        r, sha = [x.strip() for x in part.split('=', 1)]
        if r not in C or g('cat-file', '-e', sha + '^{commit}').returncode != 0:
            rows.append(('L3M.%s.frozenSame' % r, 0, 'RED:no scored root for %s, or %s is not a commit of this tree' % (r, sha[:12])))
            continue
        lf, fr, bad = ls(sha), {}, []
        def frozen(k):
            m = k.split(':', 1)[0]
            if m not in fr:
                pth = 'theories/vir/' + m + '.prla'
                fr[m] = prla_rules(raw(sha, pth)) if pth in lf else {}
            return fr[m]
        for n in rr[r]:
            for k in byname[n]:
                m, name = k.split(':', 1)
                p = 'theories/vir/' + m
                fp = frozen(k)
                fs = items(sha, p + '.ml').get('i:' + name) if p + '.ml' in lf else None
                if name not in fp or fs is None:
                    bad.append(name + ':absent at the frozen sha')
                    continue
                if fp[name][4] != R[k][4]:
                    bad.append(name + ':stored derivation differs')
                if fs != items(ext, p + '.ml').get('i:' + name):
                    bad.append(name + ':statement differs')
        ce = sorted(k.split(':', 1)[1] for k in C[r] if k.split(':', 1)[1] in frozen(k) and frozen(k)[k.split(':', 1)[1]][4] != R[k][4])
        rows += [('L3M.%s.frozenSame' % r, 0 if bad else 1, ('RED:' + '; '.join(bad)) if bad else 'MEASURED:every root\'s statement and stored derivation identical at ext and %s:LIMIT the roots only, see frozenClosureEdited' % sha[:12]),
                 ('L3M.%s.frozenClosureEdited' % r, len(ce), 'BESIDE:closure rules present at %s whose stored derivation differs at ext:' % sha[:12] + (','.join(ce) or '-'))]
    cites = lambda r, names: sum(len(ident(k) & names) for k in C[r]) if r in C else None
    q = lambda r: 'Q:no posted roots for %s' % r
    tri_mod = set().union(*[l2names.get(m, set()) for m in L3M_TRIPLE])
    names = tri_stated
    z = cites('R2', names)
    zn = sorted({n for k in C.get('R2', ()) for n in ident(k) & names})
    rows.append(('L3M.Z3.tripleCites', z or 0, ('MEASURED:virl2_* rules whose statement mentions triple{/triple_i{, named in R2\'s closure:' + (','.join(zn) or '-')) if z is not None else q('R2')))
    zm = cites('R2', tri_mod)
    zmn = sorted({n for k in C.get('R2', ()) for n in ident(k) & tri_mod})
    rows.append(('L3M.Z3.moduleCites', zm or 0, ('BESIDE:%s rules named in R2\'s closure, any statement (the reading before addendum 187):' % '/'.join(L3M_TRIPLE) + (','.join(zmn) or '-')) if zm is not None else q('R2')))
    if 'R3' in C:
        other = max([(sum(R[k][1] for k in C[r]), r) for r in C if r != 'R3'] or [(0, '-')])
        rows += [('L3M.Z4.R3C5', sum(R[k][1] for k in C['R3']), 'MEASURED:R3 closure tokens'), ('L3M.Z4.maxOtherC5', other[0], 'MEASURED:' + other[1])]
    else:
        rows.append(('L3M.Z4.R3C5', 0, q('R3')))
    step_all = l2names.get(L3M_STEP, set())
    step_rules = {n for n in step_all if L3M_STEP_RULE_RE.match(n)}
    z = cites('R4', step_rules)
    rows.append(('L3M.Z5.stepInR4', z or 0, ('MEASURED:step rules (step2_*) and step unfolds (l2step, l2iter, l2run, reach, effop) named in R4\'s closure:LIMIT step2_* are reduce rules, fired by resource and named by no text, so read L3M.Z5.stepStated beside this') if z is not None else q('R4')))
    if 'R4' in C:
        st = sorted({k.split(':', 1)[1] for k in C['R4'] if k in l3_step_stated} | {n for k in C['R4'] for n in ident(k) & step_stated})
        rows += [('L3M.Z5.allNames', cites('R4', step_all), 'BESIDE:every rule and unfold of %s named in R4\'s closure, value encoders included (the reading before addendum 194)' % L3M_STEP),
                 ('L3M.Z5.stepStated', len(st), 'BESIDE:rules in R4\'s closure stated over l2step{/l2iter{/reach{ (in-layer, or a virl2_* rule cited):' + (','.join(st) or '-')),
                 ('L3M.Z5.rootStep', sum(len(ident(k) & step_rules) for n in rr['R4'] for k in byname[n]), 'BESIDE:step rules and unfolds named in R4\'s own root derivation (the like of Lean\'s proof-text count)')]
        z5sites = sorted({'%s:%s' % (k.split(':', 1)[1], n) for k in C['R4'] for n in ident(k) & step_rules})
        rows.append(('L3M.Z5.stepNames', len({s.split(':', 1)[1] for s in z5sites}), 'BESIDE:distinct step rules and unfolds in R4\'s closure, each after the closure rule that names it, for the hand read against Z5:' + (','.join(z5sites) or '-')))
    if 'R5' in C:
        t5 = ' '.join(text(k) for k in C['R5'])
        loc = sorted({n for m in l2names.values() for n in m if 'local' in n} & set(re.findall(r"[A-Za-z0-9_']+", t5)))
        rows += [('L3M.Z6.frameApps', len(re.findall(r"(?<![A-Za-z0-9_'])%s(?![A-Za-z0-9_'])" % L3M_FRAME, t5)), 'MEASURED:%s in R5\'s closure' % L3M_FRAME),
                 ('L3M.Z6.localityCited', len(loc), 'MEASURED:virl2_* *local* names in R5\'s closure:' + (','.join(loc) or '-'))]
        pop = len({n for m in l2names.values() for n in m if 'local' in n})
        us = sorted({n for k in C['R5'] for n in ident(k) & union_stated})
        rows += [('L3M.Z6.localityPop', pop, 'BESIDE:virl2_* names containing "local", the whole population localityCited can match:LIMIT at 0 that row cannot fire, so read unionStated by hand'),
                 ('L3M.Z6.unionStated', len(us), 'BESIDE:virl2_* rules in R5\'s closure stated over st_union{, for the hand read against Z6:' + (','.join(us) or '-'))]
    else:
        rows.append(('L3M.Z6.frameApps', 0, q('R5')))
    prog = [t for p, t in l3txt.items() if bn(p).startswith('virl3_prog')]
    rows.append(('L3M.Z7.fixInTerms', sum(len(re.findall(r"(?<![A-Za-z0-9_'])fix(?![A-Za-z0-9_'])", t)) for t in prog),
                 'MEASURED:virl3_prog*' if prog else 'EMPTY:no virl3_prog module'))
    for r in ('R7', 'R8'):
        if r in rr and r in C:
            rows.append(('L3M.Z8.%sSteps' % r, sum(R[k][0] for n in rr[r] for k in byname[n]), 'MEASURED:refine steps of the root derivation(s); tokens in L3M.%s.rootTok' % r))
        else:
            rows.append(('L3M.Z8.%sSteps' % r, 0, q(r)))
    rows.append(('L3M.Z9.l3C5tok', sum(v[1] for v in R.values()), 'MEASURED:every virl3_* derivation:Q reference = the arm\'s own virp program-1 router C5, named at scoring'))
    for m in sorted({k.split(':')[0] for k in R}):
        ks = [k for k in R if k.startswith(m + ':')]
        rows.append(('L3M.C5tok.' + m, sum(R[k][1] for k in ks), 'BESIDE:%d rules; extras %d tok kept out' % (len(ks), sum(R[k][3] for k in ks))))
    rows.append(('L3M.Z2.C2', 0, 'Q:MetaPRL C2 (wf/equality children) is read from the arm\'s replay files, reported beside Lean\'s with no direction when named'))
    return rows


# The SLang arm (vir's queue row 147; amend-20 SL1-SL8, amend-22 D1-D4). DIR is a clone of the MetaPRL arm's tree, --base the sha
# it names as its pre-SLang tip, --ext the sha it names when SLang lands. Stages are read from the ARTIFACT: the FRAMEWORK
# stage is every new module that defines `SLang`, the L1 stage every new module that defines `L1SLang` or `ssig1`
# (VIR_SLANG_FW / VIR_SLANG_L1, comma-separated module names, override when the arm declares other names). SL4's root is the
# arm's L1 rule, named by VIR_SLANG_ROOT (unset => Q). The recogniser set is DERIVED from amend-19's l1_induction statement
# at base (every `X{..} = btrue in bool` premise), which is also SL4's live control. The bounds are derived from
# l1/out/counts-indm.tsv (S/2 and U+S) and counts-ind.tsv (10 x Lean), never typed.
SLM_FW_DEFS, SLM_L1_DEFS = ('SLang',), ('L1SLang', 'ssig1')
SLM_CONTROL = ('virl1_induct', 'l1_induction')
SLM_RECOG_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)\{[^{}]*\}\s*=\s*btrue\s+in\s+bool")
# SL3.binderOnly: a name followed by '.' or ':' (not '::'), possibly after a comma list of further names, is BOUND there
# (x. body · {x: T | P} · x: T * U · l, r. body), so it cannot be the L1 term of the same spelling.
SLM_BINDER_RE = re.compile(r"(?:\s*,\s*[A-Za-z_][A-Za-z0-9_']*)*\s*(?:\.|:(?!:))")


def slangm(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True, errors='replace')  # the tree holds latin-1 files
    if not base or not ext or g('cat-file', '-e', ext + '^{commit}').returncode != 0:
        return [('SLM.src', 0, 'EMPTY')]
    ls = lambda sha: set(g('ls-tree', '-r', '--name-only', sha, 'theories/').stdout.split())
    lb, le = ls(base), ls(ext)
    show = lambda sha, p: strip_ml_comments(g('show', sha + ':' + p).stdout)
    mod = lambda p: os.path.basename(p).rsplit('.', 1)[0]
    new = sorted(le - lb)
    def items(sha, p):
        out = {}
        for blk in MPL_ITEM_RE.split(show(sha, p)):
            m = re.match(r'(interactive|prim|define|declare)(?:_rw)?\s+(\S+)', blk)
            if m:
                out[m.group(1)[0] + ':' + m.group(2)] = ' '.join(blk.split())
        return out
    changed = [p for p in g('diff', '--name-only', base, ext, '--', 'theories').stdout.split() if p in lb]
    redit = dedit = 0
    for p in changed:  # only a changed file can carry an edited item
        if p.endswith('.ml') and p in le:
            b, a = items(base, p), items(ext, p)
            for k in b:
                if k not in a or b[k] != a[k]:
                    if k[0] in 'ip':
                        redit += 1
                    else:
                        dedit += 1
    prla = [p for p in changed if p.endswith('.prla')]
    other = [p for p in changed if not p.endswith(('.ml', '.prla'))]
    newml = [p for p in new if p.endswith('.ml')]
    nprim = sum(len(PRIM_RE.findall(show(ext, p))) for p in newml)
    defs = lambda p: set(re.findall(r"^(?:define\s+unfold_|declare\s+)([A-Za-z_][A-Za-z0-9_]*)", show(ext, p), re.M))
    env = lambda k: [x for x in os.environ.get(k, '').split(',') if x]
    fwm = env('VIR_SLANG_FW') or [mod(p) for p in newml if defs(p) & set(SLM_FW_DEFS)]
    l1m = env('VIR_SLANG_L1') or [mod(p) for p in newml if defs(p) & set(SLM_L1_DEFS) and mod(p) not in fwm]
    src = 'DECLARED' if env('VIR_SLANG_FW') or env('VIR_SLANG_L1') else 'MEASURED'
    # the SL6 stage (vir's queue row 182, ARM49): a NEW module, neither fw nor l1, holding the statement of a VIR_SLANG_SL6 rule. Its
    # rules count for SL6's slots and get their own SL8 line; they never enter SL5 (amend-20 SL5(a) prices the per-form rule and
    # what is under it, and SL6 is a check ON that stage). Declared before the arm's SL6 landed (mojave 14:13, vir_l1sl6).
    sl6 = env('VIR_SLANG_SL6')
    def sl6names(p):
        return {m.group(1) for blk in MPL_ITEM_RE.split(show(ext, p)) for m in [re.match(r'interactive(?:_rw)?\s+(\S+)', blk)] if m}
    sl6m = [mod(p) for p in newml if mod(p) not in fwm and mod(p) not in l1m and sl6names(p) & set(sl6)]
    path = lambda m, e: next((p for p in le if mod(p) == m and p.endswith(e)), None)
    rows = [('SLM.newFiles', len(new), 'BESIDE:' + (','.join(os.path.basename(p) for p in new) or '-')),
            ('SLM.stage.fw', len(fwm), src + ':' + (','.join(fwm) or '-')),
            ('SLM.stage.l1', len(l1m), src + ':' + (','.join(l1m) or '-')),
            ('SLM.stage.sl6', len(sl6m), 'MEASURED:new modules holding a VIR_SLANG_SL6 statement, outside fw and l1:' + (','.join(sl6m) or '-')),
            ('SLM.SL1.rulesEdited', redit, 'MEASURED:pre-existing theories/**/*.ml rules (interactive/prim) edited or removed, comments stripped'),
            ('SLM.SL1.defsEdited', dedit, 'MEASURED'),
            ('SLM.SL1.prlaChanged', len(prla), 'MEASURED:' + (','.join(os.path.basename(p) for p in prla) or '-')),
            ('SLM.SL1.otherChanged', len(other), 'BESIDE:' + (','.join(other) or '-')),
            ('SLM.SL2.newPrims', nprim, 'MEASURED:prim/prim_rw in new .ml'),
            ('SLM.SL2.grounded', 0, 'Q:the arm\'s REPLAY post (status_all, fresh session)')]
    # SL3: the framework modules' own text (.ml and .mli, comments stripped) against L1's operators and every term a
    # virl1_*/virl2_* module defines or declares (the L2 Y1 content test), plus the module prefixes themselves.
    sh = ind_shapes(g('show', base + ':theories/vir/virl1_sig.ml').stdout) if 'theories/vir/virl1_sig.ml' in lb else {}
    vterms = set(sh)
    for p in le:
        if re.match(r'virl[12]_', os.path.basename(p)) and p.endswith('.ml'):
            vterms |= defs(p)
    vre = re.compile(r"(?<![A-Za-z0-9_'])(%s)(?![A-Za-z0-9_'])" % '|'.join(map(re.escape, sorted(vterms | {'virl1_', 'virl2_', 'Virl1_', 'Virl2_'}))))
    hits = set()
    termpos = set()  # hits with at least one occurrence NOT in binder position (BESIDE; SL3.hits stays the scored row)
    for m in fwm:
        for e in ('.ml', '.mli'):
            q = path(m, e)
            if q:
                txt = show(ext, q)
                for mo in vre.finditer(txt):
                    h = '%s:%s' % (m, mo.group(1))
                    hits.add(h)
                    if not SLM_BINDER_RE.match(txt, mo.end()):  # SLM-BINDER
                        termpos.add(h)
    rows.append(('SLM.SL3.hits', len(hits), 'MEASURED:' + (','.join(sorted(hits)) or '-')))
    bo = sorted(hits - termpos)
    rows.append(('SLM.SL3.binderOnly', len(bo), 'BESIDE:hits whose every occurrence is a bound name (x. / x: / x, y.), never a term; SL3 is still read by hand:' + (','.join(bo) or '-')))
    # the rules of the new modules: stored proofs (.prla) by MODULE:NAME, statements (.ml) by name
    R, st, stage, stmod = {}, {}, {}, {}
    for p in new:
        if p.endswith('.prla'):
            for n, v in prla_rules(g('show', ext + ':' + p).stdout).items():
                R[n] = v; stage[n] = 'fw' if mod(p) in fwm else 'l1' if mod(p) in l1m else 'sl6' if mod(p) in sl6m else '-'  # SLM-SL6-STAGEMAP
        elif p.endswith('.ml'):
            for blk in MPL_ITEM_RE.split(show(ext, p)):
                m = re.match(r'interactive(?:_rw)?\s+(\S+)', blk)
                if m:
                    st[m.group(1)] = blk
                    stmod[m.group(1)] = 'fw' if mod(p) in fwm else 'l1' if mod(p) in l1m else 'sl6' if mod(p) in sl6m else '-'
    # SL4: the recogniser set and its live control, derived from amend-19's rule at base
    cp = 'theories/vir/%s.ml' % SLM_CONTROL[0]
    ctl = ''
    if cp in lb:
        for blk in MPL_ITEM_RE.split(show(base, cp)):
            if re.match(r'interactive\s+%s\b' % re.escape(SLM_CONTROL[1]), blk):
                ctl = blk
    recog = sorted(set(SLM_RECOG_RE.findall(ctl)))
    rows.append(('SLM.SL4.control', len(recog), 'MEASURED:recognisers in %s\'s premises at base:' % SLM_CONTROL[1] + (','.join(recog) or '-')))
    root = os.environ.get('VIR_SLANG_ROOT', '')
    if not root:
        rows += [('SLM.SL4.recogHits', 0, 'Q:VIR_SLANG_ROOT unset (the arm names its L1 rule)')]
    elif not recog:
        rows += [('SLM.SL4.recogHits', 0, 'INVALID:the control derived no recogniser, so an absence proves nothing')]
    else:
        RT = {n: st.get(n, '') + ' ' + ' '.join(R[n][4] if n in R else []) for n in set(R) | set(st)}
        names = set(RT)
        seen, todo = set(), [root] if root in names else []
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo += list(mpl_refs(x, RT[x], names))  # SLM-CLOSURE
        rre = re.compile(r"(?<![A-Za-z0-9_'])(%s)(?![A-Za-z0-9_'])" % '|'.join(map(re.escape, recog)))
        rh = sorted({'%s:%s' % (n, h) for n in seen for h in rre.findall(RT[n])})
        rows += [('SLM.SL4.closure', len(seen), ('MEASURED:' if root in names else 'EMPTY:no rule ') + root),
                 ('SLM.SL4.recogHits', len(rh), ('MEASURED:' if root in names else 'EMPTY:no such rule, so an absence proves nothing:') + (','.join(rh) or '-')),
                 ('SLM.SL4.rootStatement', len(set(rre.findall(st.get(root, '')))), 'BESIDE:recognisers in the root\'s own premises')]
    # SL5 / SL8 / D1-D2, the bounds derived from the amend-19 and Lean records
    here = os.path.dirname(os.path.abspath(__file__))
    def rec(f, key):
        f = os.path.join(here, '..', 'l1', 'out', f)
        return next((int(r[2]) for r in (l.split('\t') for l in (read(f).splitlines() if os.path.isfile(f) else [])) if len(r) > 2 and r[1] == key), 0)
    U, S, L = rec('counts-indm.tsv', 'INDM.I5.U.C5tok'), rec('counts-indm.tsv', 'INDM.I5.S.C5tok'), rec('counts-ind.tsv', 'IND.I3.proofTokens')
    tok = lambda sg: sum(R[n][1] for n in R if stage[n] == sg)
    steps = lambda sg: sum(R[n][0] for n in R if stage[n] == sg)
    fwt, l1t = tok('fw'), tok('l1')
    rows += [('SLM.SL5.L1.C5tok', l1t, 'MEASURED:bound S/2 = %d (amend-19 S %d); D2 floor 10 x Lean = %d' % (S // 2, S, 10 * L)),
             ('SLM.SL5.fw.C5tok', fwt, 'MEASURED'),
             ('SLM.SL5.total.C5tok', fwt + l1t, 'MEASURED:bound U+S = %d' % (U + S)),
             ('SLM.SL5.L1.ratioX100', l1t * 100 // L if L else 0, ('MEASURED:vs Lean %d' % L) if L else 'EMPTY:no Lean counts'),
             ('SLM.SL5.total.ratioX100', (fwt + l1t) * 100 // L if L else 0, ('MEASURED:vs Lean %d' % L) if L else 'EMPTY:no Lean counts'),
             ('SLM.SL8.fw.rules', len([n for n in R if stage[n] == 'fw']), 'MEASURED'), ('SLM.SL8.fw.steps', steps('fw'), 'MEASURED'),
             ('SLM.SL8.l1.rules', len([n for n in R if stage[n] == 'l1']), 'MEASURED'), ('SLM.SL8.l1.steps', steps('l1'), 'MEASURED'),
             ('SLM.SL8.sl6.rules', len([n for n in R if stage[n] == 'sl6']), 'MEASURED:reported, never in SL5'),
             ('SLM.SL8.sl6.steps', steps('sl6'), 'MEASURED'), ('SLM.SL8.sl6.C5tok', tok('sl6'), 'MEASURED:reported, never in SL5'),
             ('SLM.unstaged.rules', len([n for n in R if stage[n] == '-']), 'BESIDE:' + (','.join(sorted(n for n in R if stage[n] == '-')) or '-')),
             ('SLM.extras.C5tok', sum(R[n][3] for n in R), 'BESIDE:stale subtrees, NOT the proof'),
             ('SLM.SL7.setType', 0, 'Q:reported only if the arm states the rule over set types'),
             ('SLM.D4.tacticLine', 0, 'Q:the arm\'s ledger line for tactic building, NEVER folded into C5')]
    # SL6 (vir's queue row 181, ARM48): VIR_SLANG_SL6 = six rule names, slots type-fwd, type-bwd, atom-fwd, atom-bwd, expr-fwd,
    # expr-bwd. A slot counts only with a STORED derivation in an L1-stage module AND a statement naming L1SLang and the slot's
    # recogniser. The sort arguments (the arm's map, D-S2) are printed BESIDE for the hand read; direction is read by hand too.
    if not sl6:
        rows.append(('SLM.SL6.directions', 0, 'Q:VIR_SLANG_SL6 unset (the arm names six rules: type/atom/expression x both)'))
    elif len(sl6) != 6:
        rows.append(('SLM.SL6.directions', len(sl6), 'INVALID:VIR_SLANG_SL6 must name exactly six rules, got %d' % len(sl6)))
    else:
        slot_rx = [r'\bis_tyterm\{'] * 2 + [r'\bwfs\{'] * 4
        proved, recog, both, miss, seen6 = 0, 0, 0, [], []
        for n, rx in zip(sl6, slot_rx):
            stt = strip_ml_comments(st.get(n, ''))
            ok_p = ok_r = False
            if stmod.get(n) in ('l1', 'sl6'):  # SLM-SL6-STAGE (the STATEMENT's module; `stage` is keyed by stored proofs)
                if R.get(n, (0,))[0] > 0:  # SLM-SL6-STORED
                    ok_p = True
            if 'L1SLang{' in stt:
                if rx and re.search(rx, stt):  # SLM-SL6-RECOG
                    ok_r = True
            proved += ok_p; recog += ok_r; both += ok_p and ok_r
            if not ok_p:
                miss.append(n)
            args = re.findall(r'L1SLang\{[^{}]*\}', stt)[:1] + re.findall(r'(?:is_tyterm|wfs)\{[^{}]*', stt)[:1]
            seen6.append('%s:%s' % (n, '/'.join(args) or '-'))
        rows += [('SLM.SL6.directions', both, 'MEASURED:slots with a stored proof AND the slot\'s recogniser beside L1SLang; direction and sorts read by hand'),
                 ('SLM.SL6.proved', proved, 'MEASURED:stored derivation >= 1 step in an L1-stage or SL6-stage module' + ('; missing:' + ','.join(miss) if miss else '')),
                 ('SLM.SL6.recogMatch', recog, 'BESIDE:' + ','.join(seen6))]
    return rows


# The surface-syntax arm (OBJECT-SURFACE-L1, PREDICTIONS-amend-25 SU1–SU8; vir's queue row 403). DIR is a clone of the MetaPRL arm's
# tree, --base its L5-closed sha (2d9a6c7f0, the object's base), --ext the sha it names when it posts the surface work. The arm
# NAMES its rules, by env (the object fixes the targets, not the names): VIR_SURF_ROOT (§1's rule), VIR_SURF_SAFETY (§2's four,
# comma-separated, order preservation,progress,safety,determinism), VIR_SURF_INLINE (§3's rule). Unset ⇒ that row is Q, never 0.
# SU2's needle is its own control: it must read > 0 on l1s_induction's statement AT BASE, or every SU2/SU7/SU8 zero is VOID.
# SURFACE-E1's reading (errata, before any proof): a token inside a sort's DEFINITION is not in a statement and is not counted; the
# new modules' `define`s that carry one are printed BESIDE as the residue. SU3, SU5 and the per-case reading of SU4 stay hand reads;
# the rows below give the reader the premises, the classes and the counts.
SURF_TOK_RE = re.compile(r"(?<![A-Za-z0-9_'])(mk_bterm|bdepth|BTerm|L1Lang|wfs|is_tyterm|isNum|tyok)(?![A-Za-z0-9_'])")
SURF_CONTROL = ('vir_l1slang', 'l1s_induction')
SURF_EXISTING = ('preservation', 'progress', 'safety', 'determinism')  # virl1_pres at base: what §2 derives FROM
SURF_BINDER_IN_RE = re.compile(r"\w\s*\.[\s\S]*\}\s+in\s+\S+\s*$")   # `a_lam{'ty; x.'e 'x} in L1Atom`: a binder form's membership
SURF_DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*\s*:(?!:)")        # `ty: L1Ty`, `e: L1Atom -> L1Exp`
SURF_MOTIVE_RE = re.compile(r"^'P[A-Za-z0-9_]*\[")
SURF_VAR_RE = re.compile(r"(?<![A-Za-z0-9_'])var\{")
# SURFACE-E4 (errata, after the arm's §2 design, before any §2 file): three reports BESIDE SU7, directions only, never a verdict.
# VIR_SURF_RULES = form=rule,… (the arm's per-form §2 rules; a NEGATIVE rule, e.g. e_eff's "not styp", is named the same way).
SURF_E4_FORMS = ('num_z', 'num_b0', 'num_b1', 'num_neg', 'a_true', 'a_false', 'a_prim1', 'a_prim2', 'a_lam', 'a_fix',
                 'e_ret', 'e_let', 'e_eff', 'e_app', 'e_if')
SURF_E4_BINDERS = ('e_let', 'e_eff', 'a_lam', 'a_fix')
SURF_TVAR_RE = re.compile(r"(?<![A-Za-z0-9_'])tvar")                  # E4's falsifier: a tvar clause in a surface signature
SURF_SIG_FILES = ('theories/vir/vir_l1slang.ml', 'theories/vir/virl1_sig.ml')
SURF_SIG_CONTROL = re.compile(r"(?<![A-Za-z0-9_'])arrow_op(?![A-Za-z0-9_'])")   # ssig1 names it; 0 ⇒ the needle saw no signature


def surf_split(s, sep):
    """split s on the one-character sep at bracket depth 0 ({ [ ( )."""
    out, d, cur = [], 0, ''
    for ch in s:
        if ch in '{[(':
            d += 1
        elif ch in '}])':
            d -= 1
        if ch == sep and d == 0:
            out.append(cur); cur = ''
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out if x.strip()]


def surf_sequents(stmt):
    """[(label, hyps, concl)] for every `[label] sequent { hyps >- concl }` in a rule's statement, in order; the last is the goal."""
    out, i = [], 0
    for m in re.finditer(r"(?:\[([A-Za-z0-9_']+)\]\s*)?sequent\s*\{", stmt):
        if m.start() < i:
            continue
        j, d = m.end(), 1
        while j < len(stmt) and d:
            d += {'{': 1, '}': -1}.get(stmt[j], 0); j += 1
        body = stmt[m.end():j - 1]; i = j
        k, d2 = None, 0
        for q in range(len(body) - 1):
            d2 += {'{': 1, '}': -1, '[': 1, ']': -1, '(': 1, ')': -1}.get(body[q], 0)
            if d2 == 0 and body[q:q + 2] == '>-':
                k = q; break
        hyps, concl = (body[:k], body[k + 2:]) if k is not None else ('', body)
        out.append((m.group(1) or '-', [h for h in surf_split(hyps, ';') if h != '<H>'], concl.strip()))
    return out


def surfm(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True, errors='replace')
    if not base or not ext or g('cat-file', '-e', ext + '^{commit}').returncode != 0:
        return [('SU.src', 0, 'EMPTY')]
    ls = lambda sha: set(g('ls-tree', '-r', '--name-only', sha, 'theories/').stdout.split())
    lb, le = ls(base), ls(ext)
    show = lambda sha, p: strip_ml_comments(g('show', sha + ':' + p).stdout)
    new = sorted(le - lb)
    changed = [p for p in g('diff', '--name-only', base, ext, '--', 'theories').stdout.split() if p in lb and p in le]
    def items(sha, p):
        out = {}
        for blk in MPL_ITEM_RE.split(show(sha, p)):
            m = re.match(r'(interactive_rw|interactive|prim_rw|prim|define|declare)\s+(\S+)', blk)
            if m:
                out[m.group(2)] = (m.group(1), ' '.join(blk.split()))
        return out
    # SU1: the census (slangm's form): pre-existing items edited or removed; prims new anywhere (new files, or added to old ones)
    redit = dedit = nprim = 0
    for p in changed:
        if p.endswith('.ml'):
            b, a = items(base, p), items(ext, p)
            for k, (kind, txt) in b.items():
                if k not in a or a[k][1] != txt:
                    if kind.startswith(('interactive', 'prim')):
                        redit += 1
                    else:
                        dedit += 1
            nprim += sum(1 for k, (kind, _) in a.items() if kind.startswith('prim') and k not in b)
    nprim += sum(len(PRIM_RE.findall(show(ext, p))) for p in new if p.endswith('.ml'))
    prla_changed = [p for p in changed if p.endswith('.prla')]
    rows = [('SU.newFiles', len(new), 'BESIDE:' + (','.join(os.path.basename(p) for p in new) or '-')),
            ('SU.SU1.rulesEdited', redit, 'MEASURED:pre-existing theories/**/*.ml interactive/prim items edited or removed, comments stripped'),
            ('SU.SU1.defsEdited', dedit, 'MEASURED'),
            ('SU.SU1.newPrims', nprim, 'MEASURED:prim/prim_rw new at ext (new files, and new items in old files)'),
            ('SU.SU1.prlaChanged', len(prla_changed), 'BESIDE:a stored proof re-saved is not an edit by itself:' + (','.join(os.path.basename(p) for p in prla_changed) or '-')),
            ('SU.SU1.grounded', 0, 'Q:the arm\'s REPLAY post (status_all, fresh session)')]
    # statements and stored proofs at ext: new files, and items new in changed files
    st, kinds = {}, {}
    for p in new + changed:
        if p.endswith('.ml'):
            b = items(base, p) if p in lb else {}
            for k, (kind, txt) in items(ext, p).items():
                if k not in b or b[k][1] != txt:
                    st[k], kinds[k] = txt, kind
    basenames = set()
    for p in changed:
        if p.endswith('.prla'):
            basenames |= set(prla_rules(g('show', base + ':' + p).stdout))
    R = {}
    for p in new + prla_changed:
        if p.endswith('.prla'):
            for n, v in prla_rules(g('show', ext + ':' + p).stdout).items():
                if n not in basenames:
                    R[n] = v
    body = lambda n: re.sub(r'^\S+\s+\S+\s*', '', st.get(n, ''), count=1)   # the statement without `interactive <name>`
    toks = lambda t: SURF_TOK_RE.findall(t)
    # the SU2 control: the needle on the object's own bterm rule at base
    cp = 'theories/vir/%s.ml' % SURF_CONTROL[0]
    ctl = items(base, cp).get(SURF_CONTROL[1], ('', ''))[1] if cp in lb else ''
    cn = len(set(toks(re.sub(r'^\S+\s+\S+\s*', '', ctl, count=1))))
    void = '' if cn else 'VOID:the control read 0, so a 0 here is not a pass:'
    rows.append(('SU.SU2.control', cn, ('MEASURED:distinct SU2 tokens in %s\'s statement at base (%s)' % (SURF_CONTROL[1], SURF_CONTROL[1])) if ctl else 'INVALID:no %s at base' % SURF_CONTROL[1]))
    resid = sorted(k for k in st if kinds[k] == 'define' and toks(st[k]))
    rows.append(('SU.SU2.sortDefResidue', len(resid), 'BESIDE:SURFACE-E1, definitions carrying an SU2 token (not counted):' + (','.join(resid) or '-')))
    env = lambda k: [x for x in os.environ.get(k, '').split(',') if x]
    root = os.environ.get('VIR_SURF_ROOT', '')
    def closure(names):
        RT = {n: st.get(n, '') + ' ' + ' '.join(R[n][4] if n in R else []) for n in set(R) | set(st)}
        seen, todo = set(), [n for n in names if n in RT]
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x); todo += list(mpl_refs(x, RT[x], set(RT)))
        return seen, RT
    if not root:
        rows += [('SU.SU2.tokens', 0, 'Q:VIR_SURF_ROOT unset (the arm names §1\'s rule)')]
    elif root not in st:
        rows += [('SU.SU2.tokens', 0, 'EMPTY:no new statement named %s, so an absence proves nothing' % root)]
    else:
        tk = toks(body(root))
        seqs = surf_sequents(body(root))
        cases = [s for s in seqs[:-1] if s[0] != 'wf']
        mem, extra, binder, var = [], [], [], []
        for lab, hyps, concl in cases:
            for h in hyps:
                if SURF_BINDER_IN_RE.search(h):  # SURF-MEMBERSHIP
                    mem.append(lab)
                elif re.match(r'all\s', h):
                    binder.append(lab)
                elif SURF_DECL_RE.match(h) or SURF_MOTIVE_RE.match(h) or h.startswith('all_list{'):
                    pass
                else:
                    extra.append('%s:%s' % (lab, h))
            if SURF_VAR_RE.search(concl):
                var.append(lab)
        seen, _ = closure([root])
        c5 = sum(R[n][1] for n in seen if n in R)
        rows += [('SU.SU2.tokens', len(tk), (void or 'MEASURED:') + 'SU2 tokens in %s\'s statement:' % root + (','.join(sorted(set(tk))) or '-')),
                 ('SU.SU3.binderPremises', len(binder), 'BESIDE:HOAS `all` hypotheses, by case; the form is read by hand:' + (','.join(binder) or '-')),
                 ('SU.SU4.membership', len(mem), 'MEASURED:binder-form membership hypotheses (predicted 4), by case:' + (','.join(mem) or '-')),
                 ('SU.SU4.extra', len(extra), 'MEASURED:hypotheses that are none of: a declaration, a motive, an `all`, an all_list, a membership:' + (' | '.join(extra) or '-')),
                 ('SU.SU4.cases', len(cases), 'BESIDE:non-[wf] premises:' + (','.join(s[0] for s in cases) or '-')),
                 ('SU.SU4.wf', len(seqs[:-1]) - len(cases), 'BESIDE:[wf] premises'),
                 ('SU.SU5.varCases', len(var), 'MEASURED:premises whose conclusion names var{…}:' + (','.join(var) or '-')),
                 ('SU.SU6.C5tok', c5, 'MEASURED:bound 30000; whitespace tokens of the stored proofs of %s\'s closure among NEW rules (l1s_induction\'s own is not new)' % root),
                 ('SU.SU6.closure', len([n for n in seen if n in R]), 'BESIDE:' + (','.join(sorted(n for n in seen if n in R)) or '-')),
                 ('SU.SU6.unstored', len([n for n in seen if n not in R]), 'BESIDE:closure statements with no stored proof (0 tokens):' + (','.join(sorted(n for n in seen if n not in R)) or '-'))]
    saf = env('VIR_SURF_SAFETY')
    if not saf:
        rows.append(('SU.SU7.tokens', 0, 'Q:VIR_SURF_SAFETY unset (the arm names §2\'s four)'))
    elif len(saf) != 4 or any(n not in st for n in saf):
        rows.append(('SU.SU7.tokens', 0, 'INVALID:VIR_SURF_SAFETY must name four new statements; missing:' + (','.join(n for n in saf if n not in st) or 'count %d' % len(saf))))
    else:
        bad = ['%s:%s' % (n, t) for n in saf for t in sorted(set(toks(body(n))))]
        seen, RT = closure(saf)
        bp = 'theories/vir/virl1_pres.ml'
        exist = [n for n in SURF_EXISTING if n in (items(base, bp) if bp in lb else {})]
        text = ' '.join(RT[n] for n in seen)
        cites = [n for n in exist if n not in st and re.search(r"(?<![A-Za-z0-9_'])%s(?![A-Za-z0-9_'])" % re.escape(n), text)]
        br = sorted(n for n in seen if n not in saf and toks(body(n)) and 'tyok' in toks(body(n)))
        safe_txt = ' '.join(body(n) for n in saf)
        dhead = lambda n: (re.match(r"\s*:?\s*([A-Za-z_][A-Za-z0-9_]*)", body(n)) or re.match('()', '')).group(1)   # `define unfold_x : x{…} <--> …`
        bdef = [n for n in br if kinds.get(n) == 'define' and dhead(n) and re.search(r"(?<![A-Za-z0-9_'])%s\{" % re.escape(dhead(n)), safe_txt)]
        rows += [('SU.E4.bridgeDefinitional', len(bdef), 'BESIDE:SURFACE-E4 1, bridges that are the DEFINITION of a judgement the safety statements use (cost 0 by construction); a define naming tyok that no safety statement uses (a motive) is not one:' + (','.join(bdef) or '-')),
                 ('SU.SU7.tokens', len(bad), (void or 'MEASURED:') + (','.join(bad) or '-')),
                 ('SU.SU7.citesExisting', len(cites), ('MEASURED:' if exist else 'INVALID:no base theorem found:') + 'base virl1_pres theorems named in the closure:' + (','.join(cites) or '-')),
                 ('SU.SU7.bridges', len(br), 'MEASURED:closure rules naming tyok in their statement (predicted 1):' + (','.join(br) or '-')),
                 ('SU.SU7.closure', len(seen), 'BESIDE:re-proof vs derivation is read by hand from the closure')]
    rmap = dict(x.split('=', 1) for x in env('VIR_SURF_RULES') if '=' in x)
    if not rmap:
        rows.append(('SU.E4.coverage', 0, 'Q:VIR_SURF_RULES unset (form=rule,…; the arm names §2\'s per-form rules)'))
    else:
        have = [f for f in SURF_E4_FORMS if rmap.get(f) in st]
        bad_f = sorted(f for f in rmap if f not in SURF_E4_FORMS)
        rows.append(('SU.E4.coverage', len(have), ('INVALID:unknown forms %s; ' % ','.join(bad_f) if bad_f else 'BESIDE:') + 'of %d typable forms; missing:' % len(SURF_E4_FORMS) + (','.join(f for f in SURF_E4_FORMS if f not in have) or '-')))
        rt = ['%s:%s' % (rmap[f], t) for f in have for t in sorted(set(toks(body(rmap[f]))))]
        rows.append(('SU.E4.ruleTokens', len(rt), (void or 'BESIDE:') + 'SU2 tokens in the per-form rules\' statements:' + (','.join(rt) or '-')))
        bf = ['%s:%s' % (f, 'token' if re.search(r"(?<![A-Za-z0-9_'])a_tvar\{", body(rmap[f])) else 'hoas') for f in SURF_E4_BINDERS if f in have]
        rows.append(('SU.E4.binderTokenForm', sum(1 for x in bf if x.endswith(':token')), 'BESIDE:binder rules naming a_tvar in their statement; hoas is the absence, confirmed by hand:' + (','.join(bf) or '-')))
    sig = [(p, show(ext, p)) for p in SURF_SIG_FILES if p in le]
    tv = sum(len(SURF_TVAR_RE.findall(t)) for _, t in sig)
    sc = sum(len(SURF_SIG_CONTROL.findall(t)) for _, t in sig)
    rows.append(('SU.E4.tvarInSig', tv, ('MEASURED:' if sc else 'VOID:the control (arrow_op) read 0, so a 0 here is not a pass:') + 'tvar in %s at ext (E4 item 3 is wrong if > 0)' % (','.join(os.path.basename(p) for p, _ in sig) or 'no signature file')))
    inl = os.environ.get('VIR_SURF_INLINE', '')
    if not inl:
        rows.append(('SU.SU8.primRules', 0, 'Q:VIR_SURF_INLINE unset (the arm names §3\'s rule)'))
    elif inl not in st:
        rows.append(('SU.SU8.primRules', 0, 'EMPTY:no new statement named %s' % inl))
    else:
        rows += [('SU.SU8.primRules', int(kinds[inl].startswith('prim')), 'MEASURED:%s is %s' % (inl, kinds[inl])),
                 ('SU.SU8.tokens', len(toks(body(inl))), (void or 'MEASURED:') + (','.join(sorted(set(toks(body(inl))))) or '-')),
                 ('SU.SU8.stored', int(R.get(inl, (0,))[0] > 0), 'MEASURED:a stored derivation of >= 1 step'),
                 ('SU.SU8.form', 0, 'Q:SURFACE-E3 (a) value premise or (b) general atom, read by hand')]
    rows.append(('SU.lessons', 0, 'BESIDE:O104, the arm\'s lessons-learned log, is read beside the scores and never scored'))
    return rows


def w8(repo, base, ext, prefix):
    ls = lambda sha: [x for x in subprocess.run(['git', '-C', repo, 'ls-tree', '-r', '--name-only', sha, prefix],
                                                 capture_output=True, text=True).stdout.split() if x.endswith('.lean')]
    old, new = ls(base), ls(ext)
    if not old:
        return [('W8.defsEdited', 0, 'EMPTY')]
    before, after = {}, {}
    for p in old:
        before.update(lean_decls_mod(git_show(repo, base, p) or ''))
        a = git_show(repo, ext, p)
        if a is not None:
            after.update(lean_decls_mod(a))
    defs, thms = [], []
    for n in before:
        if after.get(n) == before[n]:
            continue
        if not ISTHM.match(before[n]):
            defs.append(n)
        else:
            thms.append(n)
    return [('W8.defsEdited', len(defs), 'MEASURED:' + (','.join(defs) or '-')),
            ('W8.thmEdited', len(thms), 'BESIDE:' + (','.join(thms) or '-')),
            ('W8.newFiles', len([p for p in new if p not in old]), 'BESIDE')]


# amend-21 Q3/Q4/Q7 on the Lean L4 arm (vir's queue row 166; l4/DECLARATIONS-LEAN.md addendum 7; selftest ARM56). DIR is the L4
# project (l4/); its siblings ../l1 ../l2 ../l3 are the imported layers. C5 of a row = the in-layer PROOF CLOSURE: theorem/lemma
# blocks reachable by name from the roots, to a fixed point, each counted once; names of an imported layer are not followed.
L4_DECL_RE = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*'
                        r'(theorem|lemma|def|structure|inductive|instance|abbrev|class)\s+([^\s({\[:]+)?', re.M)
L4_STRUCT_RE = re.compile(r'^(?:end|mutual|namespace|section|open|set_option|variable|universe|noncomputable section)\b', re.M)
L4_TOK_RE = re.compile(r"[\w'.!?]+")


def l4_strip(t):
    return re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', t)


def l4_decls(srcdir):
    """[(name, kind, block, file)] over a layer's sources, comments stripped; a block ends at the next declaration or at a
    column-0 structural line (end / mutual / namespace / set_option ...)."""
    out = []
    for p in files(srcdir, ('.lean',)):
        t = l4_strip(read(p))
        ms = list(L4_DECL_RE.finditer(t))
        for i, m in enumerate(ms):
            stop = ms[i + 1].start() if i + 1 < len(ms) else len(t)
            s = L4_STRUCT_RE.search(t, m.end(), stop)
            out.append((m.group(2) or '', m.group(1), t[m.start():s.start() if s else stop], os.path.basename(p)))
    return out


def l4_closure(decls, roots, kinds, imported):
    """the closure of `roots` over the blocks whose kind is in `kinds`; returns (indices, crossRefs)."""
    idx = {}
    for i, (n, k, _, _) in enumerate(decls):
        if k in kinds and n:
            idx.setdefault(n, set()).add(i)
            idx.setdefault(n.rsplit('.', 1)[-1], set()).add(i)
    allnames = {n for n, _, _, _ in decls if n} | {n.rsplit('.', 1)[-1] for n, _, _, _ in decls if n}
    got = set()
    for r in roots:
        got |= idx.get(r, set())
    cross = set()
    changed = True
    while changed:
        changed = False
        for i in sorted(got):
            for tok in L4_TOK_RE.findall(decls[i][2]):
                tok = tok.strip('.')
                new = (idx.get(tok, set()) | idx.get(tok.rsplit('.', 1)[-1], set())) - got - {i}
                if new:
                    got |= new
                    changed = True  # CLOSURE-FIXPOINT
    for i in got:
        for tok in L4_TOK_RE.findall(decls[i][2]):
            tok = tok.strip('.')
            short = tok.rsplit('.', 1)[-1]
            if tok not in allnames and short not in allnames and (tok in imported or short in imported):
                cross.add(tok)
    return got, cross


def l4_size(blocks_):
    toks = sum(len(b.split()) for b in blocks_)
    lines = sum(1 for b in blocks_ for ln in b.splitlines() if ln.strip())
    return toks, lines


L4_PROOF = ('theorem', 'lemma')
L4_ALL = ('theorem', 'lemma', 'def', 'structure', 'inductive', 'instance', 'abbrev', 'class')


def l4_row(tag, decls, roots, imported, srcdir, rowfiles):
    """one row's PRIMARY (proof closure) and its BESIDE lines (root-only, with definitions, file-level)."""
    got, cross = l4_closure(decls, roots, L4_PROOF, imported)
    gotd, _ = l4_closure(decls, roots, L4_ALL, imported)
    missing = [r for r in roots if not any(decls[i][0] == r or decls[i][0].rsplit('.', 1)[-1] == r for i in got)]
    st = 'MEASURED' if not missing else 'EMPTY:missing ' + ','.join(missing)
    t, ln = l4_size([decls[i][2] for i in got])
    rt, _ = l4_size([decls[i][2] for i in got if decls[i][0] in roots or decls[i][0].rsplit('.', 1)[-1] in roots])
    dt, _ = l4_size([decls[i][2] for i in gotd])
    have = [os.path.join(srcdir, f) for f in rowfiles if os.path.exists(os.path.join(srcdir, f))]
    ft = sum(len(l4_strip(read(p)).split()) for p in have)
    names = sorted({decls[i][0] for i in got})
    return t, [(tag + '.C5tok', t, st + ':%d blocks' % len(got)),
               (tag + '.C5lines', ln, 'BESIDE:non-blank lines of the closure'),
               (tag + '.root.C5tok', rt, 'BESIDE:(b) the root blocks alone'),
               (tag + '.withDefs.C5tok', dt, 'BESIDE:(c) closure over every declaration kind, %d blocks' % len(gotd)),
               (tag + '.file.C5tok', ft, ('BESIDE:(d) ' + '+'.join(os.path.basename(p) for p in have)) if have else 'EMPTY:(d) no file'),
               (tag + '.crossRefs', len(cross), 'BESIDE:imported-layer names, not followed:' + (','.join(sorted(cross)) or '-')),
               (tag + '.closure', len(names), 'NAMES:' + (','.join(names) or '-'))], (rt, dt, ft)


def leanl4(d):
    d = os.path.abspath(d)
    up = os.path.dirname(d)
    def layer(n):
        return l4_decls(os.path.join(up, 'l%d' % n, 'VIRL%d' % n))
    def names(ds):
        return {x[0] for x in ds if x[0]} | {x[0].rsplit('.', 1)[-1] for x in ds if x[0]}
    d4, d2 = layer(4), layer(2)
    imp4 = names(layer(1)) | names(d2) | names(layer(3))
    imp2 = names(layer(1))
    src4, src2 = os.path.join(d, 'VIRL4'), os.path.join(up, 'l2', 'VIRL2')
    rows = []
    par, r, pb = l4_row('L4.Q3.par', d4, ['par₄_rule'], imp4, src4, ['Rules4.lean', 'Safe.lean']); rows += r
    fr, r, fb = l4_row('L4.Q3.frame', d2, ['frame'], imp2, src2, ['Logic.lean']); rows += r
    rows.append(('L4.Q3.held', 1 if fr and par <= 3 * fr else 0, 'MEASURED:par %d vs 3 x frame %d (ratio %s)' % (par, 3 * fr, ('%.2f' % (par / fr)) if fr else '-')))
    rows.append(('L4.Q3.held.beside', ''.join('1' if b <= 3 * c else '0' for b, c in zip(pb, fb)), 'BESIDE:(b)(c)(d) in order'))
    v, r, vb = l4_row('L4.Q4.V', d4, ['N1_V', 'N4_V'], imp4, src4, ['Values.lean', 'RouterV.lean']); rows += r
    s, r, sb = l4_row('L4.Q4.S', d4, ['N1_S', 'F₄_S'], imp4, src4, ['Programs.lean', 'Router4.lean']); rows += r
    rows.append(('L4.Q4.direction', 1 if v > s else 0, 'MEASURED:V %d vs S %d (ratio %s)' % (v, s, ('%.2f' % (v / s)) if s else '-')))
    rows.append(('L4.Q4.direction.beside', ''.join('1' if b > c else '0' for b, c in zip(vb, sb)), 'BESIDE:(b)(c)(d) in order'))
    _, r, _ = l4_row('L4.Q7', d4, ['ce_fwd', 'ce_bwd'], imp4, src4, ['CE.lean']); rows += r
    sy = os.path.join(src4, 'Syntax.lean')
    rows.append(('L4.syntaxCopy.C5tok', len(l4_strip(read(sy)).split()) if os.path.exists(sy) else 0,
                 'BESIDE:Syntax.lean, file-level (addendum 1)' if os.path.exists(sy) else 'EMPTY'))
    return rows


# amend-28 MK4, the LEAN half (vir's queue row 449; selftest ARM69; compiler/DECLARATIONS-MK.md). The compiler's stage theorems' IN-LAYER
# PROOF CLOSURE, l4/DECLARATIONS-LEAN Addendum 7's measure (l4_row): S1 = s1_refines and S2 = s2_refines over compiler/VIRC (S1's
# closure never follows into S2 by construction: s1_refines names no S2 constant); S3 = s3_refines over s3/S3, with VIRC and lower
# layers IMPORTED (named in crossRefs, not followed). BESIDE S3: s3_refines_from_s2 (the composed form). DIR is the vir repo root.
def vircl(d):
    d = os.path.abspath(d)
    vc, s3 = os.path.join(d, 'compiler', 'VIRC'), os.path.join(d, 's3', 'S3')
    dv, d3 = l4_decls(vc), l4_decls(s3)
    def names(ds):
        return {x[0] for x in ds if x[0]} | {x[0].rsplit('.', 1)[-1] for x in ds if x[0]}
    low = set()
    for n in (1, 2):
        low |= names(l4_decls(os.path.join(d, 'l%d' % n, 'VIRL%d' % n)))
    rows = []
    _, r, _ = l4_row('MK4.L.S1', dv, ['s1_refines'], low, vc, ['S1.lean']); rows += r
    _, r, _ = l4_row('MK4.L.S2', dv, ['s2_refines'], low, vc, ['S2.lean']); rows += r
    _, r, _ = l4_row('MK4.L.S3', d3, ['s3_refines'], low | names(dv), s3, ['Top3.lean']); rows += r
    _, r, _ = l4_row('MK4.L.S3c', d3, ['s3_refines_from_s2'], low | names(dv), s3, ['Sem3.lean'])
    rows += [(c, v, ('BESIDE:' + st) if not st.startswith('BESIDE') else st) for c, v, st in r]
    return rows


# amend-28 MK5 (vir's queue row 450; selftest ARM70; compiler/DECLARATIONS-MK.md): the share of the MetaPRL arm's interactive rules that are
# WELL-FORMEDNESS or TYPING obligations, classified by the GOAL's CONCLUSION (the text after the rule's LAST `>-`), never by name or
# module (the 11-07 lesson). wf = a membership `X in T` with no `=` before its `in`, or a `type`/`Type` judgement. An equality
# `a = b in T` is printed as eq (not wf). interactive_rw is printed beside, never in the population. DIR holds theories/vir;
# VIR_MK5_PREFIXES = comma-separated module filename prefixes (the arm's stage modules, posted by the arm).
MK5_TYPE_RE = re.compile(r'(?:"type"\{|(?<![A-Za-z0-9_])[Tt]ype(?![A-Za-z0-9_]))')
MK5_IN_RE = re.compile(r'(?<![A-Za-z0-9_])in(?![A-Za-z0-9_])')


def mk5_concl(blk):
    i = blk.rfind('>-')
    if i < 0:
        return None
    c = blk[i + 2:]
    j = c.rfind('}')
    return ' '.join((c[:j] if j >= 0 else c).split())  # MK5-CONCL


def mk5(d):
    root = os.path.join(os.path.abspath(d), 'theories', 'vir')
    pre = [x for x in os.environ.get('VIR_MK5_PREFIXES', '').split(',') if x]
    if not pre or not os.path.isdir(root):
        return [('MK5.population', 0, 'EMPTY:VIR_MK5_PREFIXES unset or no theories/vir')]
    files_ = sorted(f for f in os.listdir(root) if f.endswith('.ml') and any(f.startswith(x) for x in pre))
    cls = {'type': [], 'member': [], 'eq': [], 'other': [], 'noconcl': []}
    rw = 0
    for f in files_:
        for blk in MPL_ITEM_RE.split(strip_ml_comments(read(os.path.join(root, f)))):
            if blk.startswith('interactive_rw'):
                rw += 1
                continue
            m = re.match(r'interactive\s+(\S+)', blk)
            if not m:
                continue
            c = mk5_concl(blk)
            name = m.group(1)
            if c is None:
                cls['noconcl'].append(name)
            elif MK5_TYPE_RE.search(c):
                cls['type'].append(name)
            elif MK5_IN_RE.search(c):
                head = c[:MK5_IN_RE.search(c).start()]
                cls['eq' if '=' in head else 'member'].append(name)
            else:
                cls['other'].append(name)
    pop = sum(len(v) for v in cls.values())
    wf = len(cls['type']) + len(cls['member'])
    rows = [('MK5.files', len(files_), 'POPULATION:' + (','.join(files_) or '-')),
            ('MK5.population', pop, 'MEASURED:interactive rules (interactive_rw excluded)'),
            ('MK5.wf', wf, 'MEASURED:type %d + member %d' % (len(cls['type']), len(cls['member']))),
            ('MK5.share.permille', (1000 * wf) // pop if pop else 0, 'MEASURED:floor(1000 x wf / population)'),
            ('MK5.held', 1 if pop and 5 * wf >= pop else 0, 'MEASURED:wf >= 20%% of population (%d vs %d)' % (5 * wf, pop)),
            ('MK5.rw', rw, 'BESIDE:interactive_rw, not in the population')]
    for k in ('type', 'member', 'eq', 'other', 'noconcl'):
        rows.append(('MK5.class.' + k, len(cls[k]), 'NAMES:' + (','.join(cls[k]) or '-')))
    return rows


# amend-28 MK2 (vir's queue row 461; selftest ARM74; compiler/DECLARATIONS-MK.md Addendum 3). TIME: the arm's POSTED start and end per stage,
# summed, in the price brief's seat-day of 8 h (Addendum 2). LEDGER is a TSV, one row per stage:
#   stage <TAB> posted start <TAB> posted end <TAB> source [<TAB> start sha <TAB> end sha]
# stage is one of X, X', S1, S2, S3, driver (X′ is read as X'). Each time is ISO 8601 WITH its offset ('Z' or ±HH:MM); a naive time has
# two readings on this box, so it reads RED, never local. source is the bus offset(s) of the post that gives the times; an uncited row
# is RED. The verdict needs all six stages: HOLDS under 4 seat-days, FALSIFIED at 4 or more, and UNREACHED while any stage is missing,
# as amend-28's scoring rule says ("UNREACHED, never FALSIFIED"). A partial sum that has already reached 4 is printed beside as the
# bound OVER, and it does not move the verdict. A ledger with any RED row reads RED. BESIDE, deciding nothing: the arm's 24 h reading, the
# union of the intervals (an overlap counted once), X + X' + S1 (the checkpoint's span; MK3 itself is read from the arm's post), and,
# with VIR_MK2_GIT and both shas, the commit-time reconstruction (committer dates).
MK2_STAGES = ('X', "X'", 'S1', 'S2', 'S3', 'driver')
UNIT_MIN = 480  # MK2-UNIT


def mk2_time(s):
    s = s.strip()
    try:
        t = datetime.datetime.fromisoformat(s[:-1] + '+00:00' if s.endswith('Z') else s)
    except ValueError:
        return None
    if t.tzinfo is None:
        return None
    return t  # MK2-TZ


def mk2(ledger):
    rows, red, have, spans = [], [], {}, []
    lines = [l for l in read(ledger).splitlines() if l.strip() and not l.lstrip().startswith('#')] if os.path.isfile(ledger) else []
    if not lines:
        return [('MK2.verdict', 'UNREACHED', 'EMPTY:no ledger rows'), ('MK2.red', 0, 'EMPTY')]
    git = os.environ.get('VIR_MK2_GIT', '')
    for n, l in enumerate(lines, 1):
        c = l.split('\t')
        st = c[0].strip().replace('′', "'") if c else ''
        src = c[3].strip() if len(c) > 3 else ''
        a, b = (mk2_time(c[1]), mk2_time(c[2])) if len(c) > 2 else (None, None)
        why = ('unknown stage %r' % st if st not in MK2_STAGES else 'duplicate stage' if st in have
               else 'naive or unparsed time' if a is None or b is None else 'end before start' if b < a else '')
        if not why:
            if not src:  # MK2-SRC
                why = 'uncited (no bus offset)'
        if why:
            red.append('row%d:%s:%s' % (n, st or '-', why))
            continue
        m = int((b - a).total_seconds()) // 60
        have[st] = m
        spans.append((a, b))
        rows.append(('MK2.%s.min' % st, m, 'MEASURED:posted %s..%s (%s)' % (c[1].strip(), c[2].strip(), src)))
        if git and len(c) > 5 and c[4].strip() and c[5].strip():
            ts = []
            for sha in (c[4].strip(), c[5].strip()):
                r = subprocess.run(['git', '-C', git, 'show', '-s', '--format=%cI', sha], capture_output=True, text=True)
                ts.append(mk2_time(r.stdout) if r.returncode == 0 else None)
            rows.append(('MK2.beside.commit.%s.min' % st, int((ts[1] - ts[0]).total_seconds()) // 60 if None not in ts else 0,
                         'BESIDE:committer dates %s..%s' % (c[4].strip()[:12], c[5].strip()[:12]) if None not in ts
                         else 'RED:a sha did not resolve in VIR_MK2_GIT (beside only)'))
    tot = sum(have.values())
    if red:
        v = 'RED'
    elif len(have) < len(MK2_STAGES):  # MK2-ALL
        v = 'UNREACHED'
    elif tot < 4 * UNIT_MIN:
        v = 'HOLDS'
    else:
        v = 'FALSIFIED'
    union, cur = 0, None
    for a, b in sorted(spans):
        if cur and a <= cur[1]:
            cur = (cur[0], max(cur[1], b))
        else:
            union += int((cur[1] - cur[0]).total_seconds()) // 60 if cur else 0
            cur = (a, b)
    union += int((cur[1] - cur[0]).total_seconds()) // 60 if cur else 0
    xs1 = sum(have.get(k, 0) for k in ('X', "X'", 'S1'))
    missing = [k for k in MK2_STAGES if k not in have]
    rows += [('MK2.stages.reached', len(have), 'MEASURED:' + (','.join(k for k in MK2_STAGES if k in have) or '-')
              + ';MISSING:' + (','.join(missing) or '-')),
             ('MK2.total.min', tot, 'MEASURED:posted durations summed'),
             ('MK2.total.seatdays.milli', 1000 * tot // UNIT_MIN, 'MEASURED:floor(1000 x minutes / %d), the 8 h seat-day' % UNIT_MIN),
             ('MK2.verdict', v, 'MEASURED:< 4 seat-days over all six stages (%d of 6 posted; %d vs %d min)' % (len(have), tot, 4 * UNIT_MIN)),
             ('MK2.red', len(red), 'RED:' + ' '.join(red) if red else 'MEASURED:none'),
             ('MK2.beside.bound', 'OVER' if tot >= 4 * UNIT_MIN else 'UNDER',
              'BESIDE:the posted sum against 4 seat-days now; OVER on a partial ledger means the six-stage total, if reached, cannot hold'),
             ('MK2.beside.seatdays24.milli', 1000 * tot // 1440, 'BESIDE:the 24 h reading, decides nothing'),
             ('MK2.beside.union.min', union, 'BESIDE:union of the posted intervals (an overlap counted once)'),
             ('MK2.beside.XtoS1.milli', 1000 * xs1 // UNIT_MIN, "BESIDE:X + X' + S1 in the 8 h unit; MK3 is read from the arm's post"),
             ('MK2.limits', 0, 'LIMIT:times are transcribed from the arm\'s posts (CORRECT-NOT-VERIFIED); this reads their form and sum, '
              'not the posts; lit head time is not read here')]
    return rows


# amend-28 MK6 (vir's queue row 462; selftest ARM75; compiler/DECLARATIONS-MK.md Addendum 4). INSTRUCTION SET: the arm's S3 emits no push, pop
# or cmov. DIR holds theories/vir at the scored sha; VIR_MK6_PREFIXES = the S3 emitter modules' filename prefixes (Addendum 2: virc3_).
# PRIMARY: every identifier in those modules' text, comments stripped, whose COMPONENTS (split on `_` and camelCase, case folded) include
# push or pop, or one starting cmov. FALSIFIED if any; HOLDS if none; UNREACHED with no such module. BESIDE: VIR_MK6_MODEL (files or dirs
# of the stage-X model, .ml/.mli) — its declared operators (`declare` and `define … :` forms), the flagged ones among them, and the model
# operators the emitter names (its emitted forms). LIMIT: the emitter's SOURCE is read, not its output on a program.
MK6_ID_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
MK6_DECL_RE = re.compile(r'^[ \t]*declare[ \t]+(?!sequent\b|typeclass\b|rewrite\b)"?([A-Za-z_][A-Za-z0-9_\']*)', re.M)
MK6_DEF_RE = re.compile(r'^[ \t]*define[ \t]+[A-Za-z_][A-Za-z0-9_\']*[ \t]*(?:\{\|[^|]*\|\}[ \t]*)?:[ \t]*"?([A-Za-z_][A-Za-z0-9_\']*)', re.M)


def mk6_flag(name):
    comps = [c for part in name.split('_') for c in re.findall(r'[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+', part)]
    comps = [c.lower() for c in comps]  # MK6-CASE
    return any(c in ('push', 'pop') or c.startswith('cmov') for c in comps)  # MK6-COMP


def mk6(d):
    root = os.path.join(os.path.abspath(d), 'theories', 'vir')
    pre = [x for x in os.environ.get('VIR_MK6_PREFIXES', '').split(',') if x]
    keep = lambda f: f.endswith('.ml') and f.startswith(tuple(pre))  # MK6-PRE
    files_ = sorted(f for f in os.listdir(root) if keep(f)) if pre and os.path.isdir(root) else []
    ids = set()
    for f in files_:
        t = strip_ml_comments(read(os.path.join(root, f)))  # MK6-STRIP
        ids |= set(MK6_ID_RE.findall(t))
    model, mfiles = set(), []
    for p in [x for x in os.environ.get('VIR_MK6_MODEL', '').split(',') if x]:
        mfiles += sorted(os.path.join(p, f) for f in os.listdir(p) if f.endswith(('.ml', '.mli'))) if os.path.isdir(p) else [p]
    for p in mfiles:
        t = strip_ml_comments(read(p)) if os.path.isfile(p) else ''
        model |= set(MK6_DECL_RE.findall(t)) | set(MK6_DEF_RE.findall(t))
    flagged = sorted(i for i in ids if mk6_flag(i))
    named = sorted(model & ids)
    mflag = sorted(m for m in model if mk6_flag(m))
    v = 'UNREACHED' if not files_ else 'FALSIFIED' if flagged else 'HOLDS'
    return [('MK6.emit.files', len(files_), 'POPULATION:' + (','.join(files_) or '-')),
            ('MK6.emit.flagged', len(flagged), 'MEASURED:' + (','.join(flagged) or 'none')),
            ('MK6.verdict', v, 'MEASURED:no identifier with a push, pop or cmov* component in the S3 emitter modules'),
            ('MK6.model.ops', len(model), 'BESIDE:' + (','.join(sorted(model)) or '-') + ' (from %d model file(s))' % len(mfiles)),
            ('MK6.model.flagged', len(mflag), 'BESIDE:' + (','.join(mflag) or 'none')),
            ('MK6.emit.ops', len(named), 'BESIDE:model operators the emitter names: ' + (','.join(named) or '-')),
            ('MK6.limits', 0, 'LIMIT:reads the emitter\'s source identifiers, not its output on a program; a form built from a string or '
             'from encoded bytes is not seen; the model\'s operators are printed so a misparse is visible')]


# amend-28 MK4, the MetaPRL HALF (vir's queue row 448; selftest ARM71; compiler/DECLARATIONS-MK.md Addendum 1). The arm's stage roots' IN-LAYER
# PROOF CLOSURE in C5 tokens, metaprll4's reading (ARM57) over a working tree: a row's closure = its posted roots + every rule of the
# stage's POOL that a closure text names as a whole identifier (fixpoint) + every pool `{| reduce |}` rule when a text invokes reduceC/T.
# The POOL is the Lean half's parallel: S1/S2 share VIRC there, S3 imports it. VIR_MK4M_POOLS='S1=virc1_;S2=virc1_,virc2_;S3=virc3_'
# (module filename prefixes); VIR_MK4M_ROOTS='S1=..;S2=..;S3=..' (the arm's posted roots). A name resolving to a stored rule of another
# vir module (theories/vir/*.prla outside the pool) is a crossRef: counted, NOT followed. DIR holds theories/vir at the scored sha.
def vircm(d):
    root = os.path.join(os.path.abspath(d), 'theories', 'vir')
    env = lambda k: {p.split('=', 1)[0].strip(): [x.strip() for x in p.split('=', 1)[1].split(',') if x.strip()]
                     for p in os.environ.get(k, '').split(';') if '=' in p}
    pools, roots = env('VIR_MK4M_POOLS'), env('VIR_MK4M_ROOTS')
    if not pools or not roots or not os.path.isdir(root):
        return [('MK4.M.src', 0, 'EMPTY:VIR_MK4M_POOLS/VIR_MK4M_ROOTS unset or no theories/vir')]
    R, byname, mod = {}, {}, {}
    for f in sorted(os.listdir(root)):
        if f.endswith('.prla'):
            for n, v in prla_rules(read(os.path.join(root, f))).items():
                k = f[:-5] + ':' + n
                R[k] = v
                byname.setdefault(n, set()).add(k)
                mod[k] = f[:-5]
    red = {}
    for f in sorted(os.listdir(root)):
        if f.endswith('.ml'):
            for n in re.findall(r'^\s*interactive(?:_rw)?\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\{\|[^|]*\breduce\b[^|]*\|\}',
                                strip_ml_comments(read(os.path.join(root, f))), re.M):
                red.update({k: 1 for k in byname.get(n, ()) if mod[k] == f[:-3]})
    rows = [('MK4.M.rules', len(R), 'MEASURED:stored derivations in theories/vir/*.prla')]
    for st in sorted(roots):
        pre = pools.get(st)
        if not pre:
            rows.append(('MK4.M.%s.pool' % st, 0, 'RED:no pool declared for this stage'))
            continue
        inp = lambda k: any(mod[k].startswith(p) for p in pre)
        miss = [n for n in roots[st] if not any(inp(k) for k in byname.get(n, ()))]
        if miss:
            rows.append(('MK4.M.%s.missing' % st, len(miss), 'RED:posted root(s) with no stored derivation in the pool:' + ','.join(miss)))
            continue
        seen, cross, todo = set(), set(), [k for n in roots[st] for k in byname[n] if inp(k)]
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            t = ' '.join(R[x][4])
            for n in set(re.findall(r"[A-Za-z0-9_']+", t)) - {x.split(':', 1)[1]}:
                ks = byname.get(n, ())
                todo += [k for k in ks if inp(k)]  # VIRCM-FIXPOINT
                cross |= {k for k in ks if not inp(k)}
            if L3M_RES_RE.search(t):
                todo += sorted(k for k in red if inp(k))  # VIRCM-RESOURCE
        cross -= seen
        rk = [k for n in roots[st] for k in byname[n] if inp(k)]
        rows += [('MK4.M.%s.C5tok' % st, sum(R[k][1] for k in seen), 'MEASURED:%d rules, in-layer closure over pool %s:LIMIT a reduce use admits every pool reduce rule, fired or not (an upper bound); other resources not modelled' % (len(seen), '+'.join(pre))),
                 ('MK4.M.%s.closure' % st, len(seen), 'BESIDE:rules in the closure:' + ','.join(sorted(seen))),
                 ('MK4.M.%s.rootTok' % st, sum(R[k][1] for k in rk), 'BESIDE:roots only'),
                 ('MK4.M.%s.steps' % st, sum(R[k][0] for k in seen), 'BESIDE:refine steps in the closure'),
                 ('MK4.M.%s.crossRefs' % st, len(cross), 'BESIDE:stored rules outside the pool named by the closure, not followed:' + (','.join(sorted(cross)) or '-'))]
        rows.append(vircm_replay(st, sorted({mod[k] for k in R if inp(k)}), R, mod))
    return rows


# vir's queue row 459 (selftest ARM73): the replay receipt beside a stage's closure (the S1 refuter's MEDIUM: no replay outside the working tree
# that wrote the archive). VIR_MK4M_REPLAY='S1=virc1_anf:LOG,virc1_lem:LOG,...' maps EVERY pool module to a replay log; a module HOLDS when
# the log's LAST `status_all: a/b complete` line has a == b == the module's stored derivations in its .prla (derived from the artifact,
# never typed); a NOSTAT session's 0/0 fails it, since every pool module holds >= 1 derivation. Unset ⇒ UNREPLAYED (the count stands, unreceipted). LIMIT printed with the verdict.
VIRCM_STAT_RE = re.compile(r'status_all:\s*(\d+)/(\d+)\s+complete')
# vir's queue row 484 (ARM76; DECLARATIONS-MK Addendum 8): the per-item form of a raw `status_all ()` transcript, read only when the log has no
# summary line. Terminal escapes and shift chars are stripped first: the shell prints them inside the "Status:" token.
VIRCM_RAW_RE = re.compile(r"Status: `([^'`\n]+)' is a ([^\n]*)")
VIRCM_ESC_RE = re.compile(r'\x1b\[[0-9;]*m|[\x0e\x0f\x0c]')


def vircm_replay(st, mods, R, mod):
    spec = {}
    for p in os.environ.get('VIR_MK4M_REPLAY', '').split(';'):
        if '=' in p and p.split('=', 1)[0].strip() == st:
            for e in p.split('=', 1)[1].split(','):
                if ':' in e:
                    spec[e.split(':', 1)[0].strip()] = e.split(':', 1)[1].strip()
    lim = ':LIMIT the log cannot show it was taken from a cold clone or at the scored sha; the receipt names its logs, the reader checks their source'
    if not spec:
        return ('MK4.M.%s.replay' % st, 0, 'UNREPLAYED:no VIR_MK4M_REPLAY entry for this stage' + lim)
    bad, rawm = [], []
    for m in mods:
        n = sum(1 for k in R if mod[k] == m)
        lg = spec.get(m)
        if not lg or not os.path.isfile(lg):
            bad.append('%s:no log' % m)
            continue
        hits = VIRCM_STAT_RE.findall(read(lg))  # VIRCM-LAST
        if hits:
            a, b = int(hits[-1][0]), int(hits[-1][1])
        else:
            # vir's queue row 484 (ARM76): a raw `status_all ()` transcript with no summary line, read item by item.
            rt = VIRCM_ESC_RE.sub('', read(lg))  # VIRCM-RAW-ESC
            st_ = {}
            for nm, x in VIRCM_RAW_RE.findall(rt):
                st_[nm] = 'incomplete' not in x and 'complete' in x  # VIRCM-RAW-INC
            if not st_:
                bad.append('%s:no status_all line and no per-item Status line' % m)
                continue
            a, b = sum(st_.values()), len(st_)
            rawm.append(m)
        if not a == b == n:  # VIRCM-EQ
            bad.append('%s:status_all %d/%d vs %d stored' % (m, a, b, n))
    extra = sorted(set(spec) - set(mods))
    if bad:
        return ('MK4.M.%s.replay' % st, 0, 'RED:' + ';'.join(bad) + lim)
    return ('MK4.M.%s.replay' % st, len(mods), 'HELD:%d pool module(s) each status_all n/n = stored derivations:%s%s%s%s'
            % (len(mods), ','.join(mods), (':BESIDE log(s) for non-pool modules ignored:' + ','.join(extra)) if extra else '',
               (':BESIDE read item by item (no summary line):' + ','.join(rawm)) if rawm else '', lim))


# amend-23 D5 on the DEFLATE arm (vir's queue row 293 (c); selftest ARM58). DIR is deflate/ (it holds VIRDeflate/). FILE-LEVEL C5 tokens, as
# L4's syntax-copy row: comments stripped, whitespace-split. The canonical-code group is the one deflate/DECLARATIONS-DEFLATE.md fixed
# before the arm's first file (Huffman.lean + Kraft.lean, "any later lemma about canonical codes goes in one of these two files"); the
# denominator is EVERY .lean the arm has, so a file the declaration did not list is counted there and NAMED in D5.undeclared (BESIDE).
D5_CANON = ('Huffman.lean', 'Kraft.lean')
D5_DECLARED = D5_CANON + ('Bits.lean', 'Spec.lean', 'Step.lean', 'Typing.lean', 'Safety.lean', 'Correct.lean', 'Run.lean')


def deflate(d):
    src = os.path.join(os.path.abspath(d), 'VIRDeflate')
    files = sorted(f for f in os.listdir(src) if f.endswith('.lean')) if os.path.isdir(src) else []
    if not all(c in files for c in D5_CANON):
        return [('D5.src', 0, 'EMPTY:canonical group missing in ' + src)]
    tok = {}
    for f in files:
        fp = os.path.join(src, f)
        tok[f] = len(l4_strip(read(fp)).split())  # D5-STRIP
    c = sum(tok[f] for f in D5_CANON)
    t = sum(tok.values())
    und = [f for f in files if f not in D5_DECLARED]
    return [('D5.canonical.C5tok', c, 'MEASURED:' + '+'.join('%s %d' % (f, tok[f]) for f in D5_CANON)),
            ('D5.total.C5tok', t, 'MEASURED:%d files' % len(files)),
            ('D5.share.permille', (1000 * c) // t if t else 0, 'MEASURED:floor(1000 x canonical / total)'),
            ('D5.held', 1 if 4 * c >= t else 0, 'MEASURED:canonical >= 25%% of total (%d vs %d)' % (4 * c, t)),
            ('D5.undeclared', len(und), 'BESIDE:' + (','.join(und) if und else 'none'))] + \
           [('D5.file.' + f, tok[f], 'BESIDE') for f in files]

# amend-21 Q1-Q8 on the MetaPRL arm (vir's queue row 209; selftest ARM57). DIR is a clone of the arm's tree, --base its L3-closed sha, --ext
# the sha scored. A row's C5 is its IN-LAYER closure, the reading of metaprll3 (ARM50): the posted roots, every virl4_* rule a closure
# text names as a whole identifier, every virl4_* `{| reduce |}` rule when a text invokes reduceC. Roots are posted by the arm, as
# VIR_L4M_ROOTS='Q3par=..;Q4S=..;Q4V=..;Q6=..;Q7=..;Q8=..'; a group's roots are unioned and counted once (the Lean arm's addendum 7).
# Q5's rate is `[wf]` premise labels per rule statement, a rule being `interactive` or `prim` and never a rewrite. PRIMARY: the six rules the
# arm names (its declarations F6; VIR_L4M_Q5) against L2's six of the same roles, because amend-21 says "the same number of rules"; fixed
# 2026-11-08 before the arm's first virl4 rule. BESIDE: L2's program rules, its module, and every rule of each layer.
L4M_RULE_KINDS = ('interactive', 'prim')
L4M_WF_RE = re.compile(r'\[wf\]')
L4M_Q5_L2 = ('triple_let', 'triple_frame', 'triple_load', 'triple_store', 'triple_free', 'triple_alloc')  # the roles of the arm's six
L4M_Q5_L2P = ('triple_let', 'triple_conseq', 'triple_step', 'triple_gstep', 'triple_if_t', 'triple_if_f', 'triple_app', 'triple_load', 'triple_store', 'triple_free', 'triple_alloc', 'triple_frame')


def metaprll4(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    if not base or not ext or g('cat-file', '-e', ext + '^{commit}').returncode != 0 or g('cat-file', '-e', base + '^{commit}').returncode != 0:
        return [('L4M.src', 0, 'EMPTY')]
    ls = lambda sha: set(g('ls-tree', '--name-only', sha, 'theories/vir/').stdout.split())
    lb, le = ls(base), ls(ext)
    raw = lambda sha, p: g('show', sha + ':' + p).stdout
    show = lambda sha, p: strip_ml_comments(raw(sha, p))
    bn = os.path.basename
    l4 = sorted(p for p in le if bn(p).startswith('virl4_') and p.endswith('.ml'))
    l4txt = {p: show(ext, p) for p in l4}
    rows = [('L4M.files', len(l4), 'MEASURED:virl4_*.ml at ext:' + (','.join(bn(p)[:-3] for p in l4) or '-')),
            ('L4M.Q2.prims', sum(len(PRIM_RE.findall(t)) for t in l4txt.values()), 'MEASURED:prim/prim_rw in virl4_*, comments stripped')]
    fw = g('diff', '--name-only', base, ext)
    if fw.returncode != 0:
        rows.append(('L4M.Q2.frameworkFiles', 0, 'RED:git diff failed, rc %d' % fw.returncode))
    else:
        out = sorted(f for f in fw.stdout.split() if not f.startswith('theories/vir/'))
        rows.append(('L4M.Q2.frameworkFiles', len(out), 'BESIDE:files outside theories/vir/ whose bytes differ, base to ext:' + (','.join(out) or '-')))

    def items(sha, p):
        o = {}
        for blk in MPL_ITEM_RE.split(show(sha, p)):
            m = re.match(r'(interactive|prim|define|declare)(?:_rw)?\s+(\S+)', blk)
            if m:
                o[m.group(1)[0] + ':' + m.group(2)] = ' '.join(blk.split())
        return o
    low = lambda p: re.match(r'virl[123]_', bn(p))
    redit = dedit = 0
    for p in sorted(x for x in lb if low(x) and x.endswith('.ml')):
        b, a = items(base, p), items(ext, p) if p in le else {}
        for k in b:
            if k not in a or b[k] != a[k]:
                if k[0] in 'ip':
                    redit += 1
                else:
                    dedit += 1
    fch = sorted(bn(p) for p in lb | le if low(p) and (p not in lb or p not in le or raw(base, p) != raw(ext, p)))
    rows += [('L4M.Q1.defsEdited', dedit, 'MEASURED:virl1_*/virl2_*/virl3_* define/declare items, base vs ext (Q1, widened at the pin)'),
             ('L4M.Q1.rulesEdited', redit, 'BESIDE:virl1_*/virl2_*/virl3_* interactive/prim items, base vs ext'),
             ('L4M.Q1.filesChanged', len(fch), 'BESIDE:virl1_*/virl2_*/virl3_* files whose bytes differ (.ml/.mli/.prla, added or removed):' + (','.join(fch) or '-'))]

    def layer(prefix):
        R, byname, rs = {}, {}, set()
        for p in sorted(le):
            if bn(p).startswith(prefix) and p.endswith('.prla'):
                for n, v in prla_rules(raw(ext, p)).items():
                    k = bn(p)[:-5] + ':' + n
                    R[k] = v
                    byname.setdefault(n, set()).add(k)
        for p in sorted(le):
            if bn(p).startswith(prefix) and p.endswith('.ml'):
                for n in re.findall(r'^\s*interactive(?:_rw)?\s+([A-Za-z_][A-Za-z0-9_\']*)\s*\{\|[^|]*\breduce\b[^|]*\|\}', show(ext, p), re.M):
                    rs |= {k for k in byname.get(n, ()) if k.startswith(bn(p)[:-3] + ':')}

        def clos(roots):
            seen, todo = set(), [k for n in roots for k in byname.get(n, ())]
            while todo:
                x = todo.pop()
                if x in seen:
                    continue
                seen.add(x)
                t = ' '.join(R[x][4])
                todo += [k for n in set(re.findall(r"[A-Za-z0-9_']+", t)) - {x.split(':', 1)[1]} for k in byname.get(n, ())]
                if L3M_RES_RE.search(t):
                    todo += sorted(rs)  # L4M-RESOURCE
            return seen
        return R, byname, clos

    R, byname, clos = layer('virl4_')
    rr = {}
    for part in [s for s in os.environ.get('VIR_L4M_ROOTS', '').split(';') if '=' in s]:
        r, ns = part.split('=', 1)
        rr[r.strip()] = [n.strip() for n in ns.split(',') if n.strip()]
    rows += [('L4M.rules', len(R), 'MEASURED:stored derivations in virl4_*.prla'),
             ('L4M.total.C5tok', sum(v[1] for v in R.values()), 'MEASURED:every stored derivation in virl4_*'),
             ('L4M.rows.rooted', len([r for r in rr if all(n in byname for n in rr[r])]),
              'MEASURED:rows whose every posted root has a stored derivation:' + (','.join('%s=%s' % (r, '+'.join(rr[r])) for r in sorted(rr)) or '-'))]
    if R:
        mk = max(sorted(R), key=lambda k: R[k][0])
        rows.append(('L4M.maxSteps', R[mk][0], 'BESIDE:most refine steps in one stored derivation, %s (the 11-06 rule: past ~100, stop and systematize)' % mk))
    C = {}
    for r in sorted(rr):
        miss = [n for n in rr[r] if n not in byname]
        if miss:
            rows.append(('L4M.%s.missing' % r, len(miss), 'RED:posted root(s) with no stored derivation:' + ','.join(miss)))
            continue
        c = clos(rr[r])
        C[r] = sum(R[k][1] for k in c)
        rows += [('L4M.%s.C5tok' % r, C[r], 'MEASURED:in-layer closure, %d rules:LIMIT a reduce use admits every virl4_* reduce rule, fired or not (an upper bound); other resources not modelled' % len(c)),
                 ('L4M.%s.rootTok' % r, sum(R[k][1] for n in rr[r] for k in byname[n]), 'BESIDE:roots only'),
                 ('L4M.%s.rootSteps' % r, sum(R[k][0] for n in rr[r] for k in byname[n]), 'BESIDE:refine steps of the roots\' own derivations')]
    R2, by2, clos2 = layer('virl2_')
    fn = os.environ.get('VIR_L4M_FRAME', L3M_FRAME)
    if fn in by2:
        fc = sum(R2[k][1] for k in clos2([fn]))
        rows.append(('L4M.Q3.frameC5tok', fc, 'BESIDE:L2 %s, in-layer closure over virl2_* (Q3 predicts the Lean ratio only; this arm reports)' % fn))
        if 'Q3par' in C and fc:
            rows.append(('L4M.Q3.parOverFrame', round(C['Q3par'] / fc, 2), 'BESIDE:reported, no prediction on this arm'))
    else:
        rows.append(('L4M.Q3.frameC5tok', 0, 'Q:no stored derivation of %s in virl2_*' % fn))
    if 'Q4S' in C and 'Q4V' in C:
        rows.append(('L4M.Q4.direction', 1 if C['Q4V'] > C['Q4S'] else 0, 'MEASURED:1 iff C5(N1-V + N4-V) > C5(N1-S + N4-S), each group a union counted once; ratio %.2f' % (C['Q4V'] / max(C['Q4S'], 1))))
    else:
        rows.append(('L4M.Q4.direction', 0, 'Q:Q4S/Q4V not both rooted'))

    def wf(prefix, names=None):
        w, n, seen = 0, 0, set()
        for p in sorted(le):
            if bn(p).startswith(prefix) and p.endswith('.ml'):
                for blk in MPL_ITEM_RE.split(show(ext, p)):
                    m = re.match(r'(interactive_rw|prim_rw|interactive|prim)\s+([A-Za-z_][A-Za-z0-9_\']*)', blk)
                    if m and m.group(1) in L4M_RULE_KINDS and (names is None or m.group(2) in names):
                        n += 1
                        w += len(L4M_WF_RE.findall(blk))
                        seen.add(m.group(2))
        return w, n, seen

    def ge(a, b, c, d):
        return a * d >= c * b  # L4M-GE
    names4 = [n.strip() for n in os.environ.get('VIR_L4M_Q5', '').split(',') if n.strip()]
    if names4:
        l4w, l4r, s4 = wf('virl4_', set(names4))
    else:
        l4w, l4r, s4 = 0, 0, set()
    l2w, l2r, s2 = wf('virl2_', set(L4M_Q5_L2))
    miss = sorted(set(names4) - s4) + sorted(set(L4M_Q5_L2) - s2)
    rows += [('L4M.Q5.l4Wf', l4w, 'MEASURED:[wf] premise labels in the statements of the rules the arm names as Q5\'s six (VIR_L4M_Q5):' + (','.join(names4) or '-')),
             ('L4M.Q5.l4Rules', l4r, 'MEASURED:those rule statements found in virl4_*'),
             ('L4M.Q5.l2Wf', l2w, 'MEASURED:[wf] premise labels, the L2 rules of the same roles at ext:' + ','.join(L4M_Q5_L2)),
             ('L4M.Q5.l2Rules', l2r, 'MEASURED:those rule statements found in virl2_*')]
    if miss:
        rows.append(('L4M.Q5.missing', len(miss), 'RED:named rule(s) with no statement:' + ','.join(miss)))
    if names4 and not miss and l4r and l2r:
        rows.append(('L4M.Q5.held', 1 if ge(l4w, l4r, l2w, l2r) else 0, 'MEASURED:1 iff rate4 >= rate2 (%d/%d vs %d/%d):LIMIT six named rules on each side; the wider populations are beside' % (l4w, l4r, l2w, l2r)))
    else:
        rows.append(('L4M.Q5.held', 0, 'Q:the six not named by the arm, or a named rule absent'))
    aw, an, _ = wf('virl4_')
    bw, bn_, _ = wf('virl2_')
    pw, pr, _ = wf('virl2_', set(L4M_Q5_L2P))
    mw, mr, _ = wf(L3M_TRIPLE[1])
    rows += [('L4M.Q5.allL4', '%d/%d' % (aw, an), 'BESIDE:every rule statement of virl4_*'),
             ('L4M.Q5.allL2', '%d/%d' % (bw, bn_), 'BESIDE:every rule statement of virl2_*'),
             ('L4M.Q5.l2Prog', '%d/%d' % (pw, pr), 'BESIDE:L2\'s eleven program rules plus the frame rule'),
             ('L4M.Q5.l2Module', '%d/%d' % (mw, mr), 'BESIDE:%s whole' % L3M_TRIPLE[1])]
    return rows


# amend-24 LV9 (l5/DECLARATIONS-LEAN Addendum 6; selftest ARM59). DIR is the l5 project. The instrument is l5/Lv9.lean, run as
# logs/lv9-NNN.log; the NEWEST such log is read, and refused unless it carries `saltbuild EXIT=0` and names no UNKNOWN routine.
# Every difference is computed here from the two printed node counts (removed = L2 - L5, signed), never read from the log.
LV9_LOG_RE = re.compile(r'^lv9-(\d+)\.log$')


def lv9(d):
    logs = os.path.join(os.path.abspath(d), 'logs')
    got = sorted((int(m.group(1)), f) for f in (os.listdir(logs) if os.path.isdir(logs) else []) for m in [LV9_LOG_RE.match(f)] if m)
    if not got:
        return [('LV9.log', 0, 'EMPTY:no lv9 log in ' + logs)]
    n, f = got[-1]
    text = read(os.path.join(logs, f))
    lines = text.splitlines()
    if 'saltbuild EXIT=0' not in (l.strip() for l in lines):
        return [('LV9.log', n, 'REFUSED:%s has no saltbuild EXIT=0' % f)]
    if 'UNKNOWN' in text:
        return [('LV9.log', n, 'REFUSED:%s names an UNKNOWN routine' % f)]
    fps = [l.split('\t') for l in lines if l.startswith('LV9FP\t')]
    recs = [l.split('\t') for l in lines if l.startswith('LV9\t')]
    rows = [('LV9.log', n, 'MEASURED:' + f), ('LV9.fingerprints', len(set(x[1] for x in fps)), 'MEASURED:library routines named')]
    calls = lambda c: [] if c == '-' else c.split(',')
    progs = {}
    for r in recs:
        _, prog, mode, kind, l2, l5, c5 = r[:7]
        l2, l5 = int(l2), int(l5)
        r_ = l2 - l5  # LV9-SIGN
        if kind == 'program':
            progs[prog] = (r_, calls(c5), l2, l5)
        else:
            rows.append(('LV9.%s.%s.removed' % (prog, mode), r_, 'MEASURED:L2 %d - L5 %d; calls %s' % (l2, l5, c5)))
            if not calls(c5) and r_ != 0:
                progs.setdefault(prog + '#lift', []).append(mode)
    for prog, v in progs.items():
        if prog.endswith('#lift'):
            continue
        r_, cs, l2, l5 = v
        lift = progs.get(prog + '#lift', [])
        rows.append(('LV9.%s.removed' % prog, r_, 'MEASURED:L2 %d - L5 %d (signed)' % (l2, l5)))
        rows.append(('LV9.%s.calls' % prog, len(cs), 'MEASURED'))
        for name in sorted(set(cs)):
            rows.append(('LV9.%s.calls.%s' % (prog, name), cs.count(name), 'MEASURED'))
        rows.append(('LV9.%s.liftNonzero' % prog, len(lift), 'MEASURED:' + (','.join(lift) if lift else 'none')))
        rows.append(('LV9.%s.direction' % prog, 'HOLDS' if cs and r_ > 0 else 'FALSIFIED', 'MEASURED:calls >= 1 and removed > 0'))
    return rows


# amend-24 LV4 + LV2 on the Lean arm (l5/DECLARATIONS-LEAN Addendum 7; selftest ARM60). DIR is the l5 project. LV4: the top-level
# arms of pres₅ and progress₅, C5 tokens per arm after l4_strip; the fix case is the LARGER of appFix/appKFix ALONE, against every
# other arm; their sum is BESIDE. LV2: the newest non-control logs/audit-NNN.log.
LV4_ARM_RE = re.compile(r'^  \| ')  # LV4-ARM
LV2_AUDIT_RE = re.compile(r'^audit-(\d+)\.log$')
LV2_OK = {'propext', 'Classical.choice', 'Quot.sound'}


def lv4_arms(path, thm, prog):
    if not os.path.isfile(path):
        return None
    lines = l4_strip(read(path)).splitlines()
    start = next((i for i, l in enumerate(lines) if l.startswith('theorem ' + thm + ' ')), None)
    if start is None:
        return None
    arms, cur = [], None
    for l in lines[start + 1:]:
        if l and not l[0].isspace():
            break
        if LV4_ARM_RE.match(l):
            if prog:
                m = re.search(r'\.([A-Za-z][A-Za-z0-9_]*)', l)
            else:
                m = re.match(r'^\s*\|\s*([A-Za-z][A-Za-z0-9_]*)', l)
            cur = [m.group(1) if m else '?', []]
            arms.append(cur)
        if cur is not None:
            cur[1].append(l)
    return [(n, len(' '.join(t).split()), len([x for x in t if x.strip()])) for n, t in arms]


def lv4_texts(path, thm, prog):
    """The same arms as lv4_arms, as (name, text)."""
    if not os.path.isfile(path):
        return []
    lines = l4_strip(read(path)).splitlines()
    start = next((i for i, l in enumerate(lines) if l.startswith('theorem ' + thm + ' ')), None)
    if start is None:
        return []
    arms, cur = [], None
    for l in lines[start + 1:]:
        if l and not l[0].isspace():
            break
        if LV4_ARM_RE.match(l):
            m = re.search(r'\.([A-Za-z][A-Za-z0-9_]*)', l) if prog else re.match(r'^\s*\|\s*([A-Za-z][A-Za-z0-9_]*)', l)
            cur = [m.group(1) if m else '?', []]
            arms.append(cur)
        if cur is not None:
            cur[1].append(l)
    return [(n, '\n'.join(t)) for n, t in arms]


LV7_TY = 'Int → Int'  # LV7-CONTENT
LV7_FIVE = ('copyR', 'fillR', 'cmpR', 'scanR', 'bitR')


def lv7_split0(t, sep):
    out, depth, cur = [], 0, ''
    i = 0
    while i < len(t):
        ch = t[i]
        if ch in '([{':
            depth += 1
        elif ch in ')]}':
            depth -= 1
        if depth == 0 and t.startswith(sep, i):
            out.append(cur); cur = ''; i += len(sep); continue
        cur += ch; i += 1
    out.append(cur)
    return out


def lv7_rows(d):
    src = os.path.join(d, 'VIRL5')
    specs = {}
    for fn_ in sorted(os.listdir(src)) if os.path.isdir(src) else []:
        if not fn_.endswith('.lean'):
            continue
        t = l4_strip(read(os.path.join(src, fn_)))
        for m in re.finditer(r'^theorem ([A-Za-z]+R)_spec\b', t, re.M):
            end = t.find('Triple₅', m.end())
            if end < 0:
                continue
            specs[m.group(1)] = t[m.end():end]
    rows, prem_all, content_all = [], 0, 0
    for name, st in sorted(specs.items()):
        cvars = [v for g in re.findall(r'\(([^():]+) : ' + re.escape(LV7_TY) + r'\)', st) for v in g.split()]
        q = st.find('∀')
        body = st[q + 1:] if q >= 0 else st
        parts = lv7_split0(body, ',')
        prem = [x.strip() for x in lv7_split0(parts[-1], '→') if x.strip()] if len(parts) > 1 else []
        cont = [x for x in prem if any(re.search(r'(?<![\w.])' + re.escape(v) + r'(?![\w])', x) for v in cvars)]
        if name in LV7_FIVE:
            prem_all += len(prem); content_all += len(cont)
        rows.append(('L5.LV7.%s.content' % name, len(cont), ('MEASURED' if name in LV7_FIVE else 'BESIDE') + ':%d premises; content vars %s' % (len(prem), ','.join(cvars) or '-')))
    five = [n for n in specs if n in LV7_FIVE]
    return [('L5.LV7.specs', len(specs), 'MEASURED:%s' % ','.join(sorted(specs)) if specs else 'EMPTY'),
            ('L5.LV7.premises', prem_all, 'MEASURED:over the five named by LV7 present (%d)' % len(five)),
            ('L5.LV7.contentPremises', content_all, 'MEASURED'),
            ('L5.LV7.direction', 'HOLDS' if five and content_all == 0 else 'FALSIFIED', 'MEASURED:0 content premises over the five')] + rows


LV5_FILES = ('Syntax.lean', 'Typing5.lean', 'Step5.lean', 'CE.lean', 'Runtime5.lean', 'Preservation5.lean', 'Progress5.lean',
             'Y5L5.lean', 'Shift5.lean', 'Subst5.lean', 'Weak5.lean', 'RTSubst5.lean', 'SemBase5.lean')  # LV5-FILES
LV5_PRES_APP = ('appLam', 'appFix', 'appKLam', 'appKFix')
LV5_PROG_APP = ('app', 'appK')


def lv5_rows(d):
    src = os.path.join(d, 'VIRL5')
    per = {f: len(CAST_RE.findall(l4_strip(read(os.path.join(src, f))))) for f in LV5_FILES if os.path.isfile(os.path.join(src, f))}
    tot = sum(per.values())
    ina = sum(len(CAST_RE.findall(t)) for n, t in lv4_texts(os.path.join(src, 'Preservation5.lean'), 'pres₅', False) if n in LV5_PRES_APP) + \
          sum(len(CAST_RE.findall(t)) for n, t in lv4_texts(os.path.join(src, 'Progress5.lean'), 'progress₅', True) if n in LV5_PROG_APP)
    rows = [('L5.LV5.hits', tot, 'MEASURED:%d of %d declared L1′ files present' % (len(per), len(LV5_FILES))),
            ('L5.LV5.inAppFix', ina, 'MEASURED:pres₅ appLam/appFix/appKLam/appKFix + progress₅ app/appK'),
            ('L5.LV5.direction', 'HOLDS' if tot >= 1 and 2 * ina >= tot else 'FALSIFIED', 'MEASURED:hits >= 1 and in-arm >= half')]
    return rows + [('L5.LV5.file.' + f, v, 'BESIDE') for f, v in sorted(per.items())]


def leanl5(d):
    d = os.path.abspath(d)
    rows = []
    pres = lv4_arms(os.path.join(d, 'VIRL5', 'Preservation5.lean'), 'pres₅', False)
    prog = lv4_arms(os.path.join(d, 'VIRL5', 'Progress5.lean'), 'progress₅', True)
    if pres is None or prog is None:
        rows.append(('L5.LV4.arms', 0, 'EMPTY:pres₅ or progress₅ not found'))
    else:
        allarms = [('pres', n, t, ln) for n, t, ln in pres] + [('prog', n, t, ln) for n, t, ln in prog]
        rows.append(('L5.LV4.arms', len(allarms), 'MEASURED:pres₅ %d + progress₅ %d' % (len(pres), len(prog))))
        for th, n, t, ln in allarms:
            rows.append(('L5.LV4.%s.%s.C5tok' % (th, n), t, 'MEASURED:%d lines' % ln))
        fix = [(t, n) for th, n, t, _ in allarms if th == 'pres' and n in ('appFix', 'appKFix')]
        rest = [(t, '%s.%s' % (th, n)) for th, n, t, _ in allarms if not (th == 'pres' and n in ('appFix', 'appKFix'))]
        if fix and rest:
            ft, fn_ = max(fix); nt, nn = max(rest)
            rows += [('L5.LV4.fixCase', ft, 'MEASURED:pres.' + fn_),
                     ('L5.LV4.nextCase', nt, 'MEASURED:' + nn),
                     ('L5.LV4.ratioPermille', (1000 * ft) // nt if nt else 0, 'MEASURED:floor(1000 x fix / next)'),
                     ('L5.LV4.fixSum', sum(t for t, _ in fix), 'BESIDE:appFix + appKFix (not the verdict)'),
                     ('L5.LV4.direction', 'HOLDS' if ft > nt else 'FALSIFIED', 'MEASURED:larger fix arm alone > every other arm')]
        else:
            rows.append(('L5.LV4.direction', 'EMPTY', 'EMPTY:no fix arm or no other arm'))
    rows += lv5_rows(d)
    rows += lv7_rows(d)
    logs = os.path.join(d, 'logs')
    got = sorted((int(m.group(1)), f) for f in (os.listdir(logs) if os.path.isdir(logs) else []) for m in [LV2_AUDIT_RE.match(f)] if m)
    if not got:
        return rows + [('L5.LV2.audit', 0, 'EMPTY:no audit log')]
    n, f = got[-1]
    lines = read(os.path.join(logs, f)).splitlines()
    if 'saltbuild EXIT=0' not in (l.strip() for l in lines):
        return rows + [('L5.LV2.audit', n, 'REFUSED:%s has no saltbuild EXIT=0' % f)]
    ax = [l for l in lines if 'depends on axioms' in l or 'does not depend on any axioms' in l]
    outside = [l for l in ax if 'depends on axioms' in l and not set(x.strip() for x in l.split('[', 1)[1].rstrip(']').split(',')) <= LV2_OK]
    sorry = sum(1 for l in ax if 'sorryAx' in l)
    rows += [('L5.LV2.audit', n, 'MEASURED:' + f), ('L5.LV2.rows', len(ax), 'MEASURED'),
             ('L5.LV2.outside', len(outside), 'MEASURED:' + (outside[0][:80] if outside else 'none')),
             ('L5.LV2.sorryAx', sorry, 'MEASURED'),
             ('L5.LV2.direction', 'HOLDS' if ax and not outside else 'FALSIFIED', 'MEASURED:every row within propext, Classical.choice, Quot.sound')]
    return rows


# amend-24 LV10 (l5/DECLARATIONS-LEAN Addendum 10; selftest ARM63): the newest green logs/lv10-NNN.log of the l5 project; a pair
# of routines with EQUAL shapes (int constants erased) counts when both are among LV7's five; copyWithinR's pairs are BESIDE.
LV10_LOG_RE = re.compile(r'^lv10-(\d+)\.log$')
LV10_BESIDE = ('copyWithinR',)  # LV10-BESIDE


def lv10(d):
    logs = os.path.join(os.path.abspath(d), 'logs')
    got = sorted((int(m.group(1)), f) for f in (os.listdir(logs) if os.path.isdir(logs) else []) for m in [LV10_LOG_RE.match(f)] if m)
    if not got:
        return [('LV10.log', 0, 'EMPTY:no lv10 log')]
    n, f = got[-1]
    lines = read(os.path.join(logs, f)).splitlines()
    if 'saltbuild EXIT=0' not in (l.strip() for l in lines):
        return [('LV10.log', n, 'REFUSED:%s has no saltbuild EXIT=0' % f)]
    recs = [l.split('\t') for l in lines if l.startswith('LV10\t')]
    main = [r for r in recs if r[1] not in LV10_BESIDE and r[2] not in LV10_BESIDE]
    side = [r for r in recs if r not in main]
    dup = [r for r in main if r[3] == '1']
    sdup = [r for r in side if r[3] == '1']
    return [('LV10.log', n, 'MEASURED:' + f), ('LV10.pairs', len(main), 'MEASURED:unordered pairs among the five'),
            ('LV10.duplicates', len(dup), 'MEASURED:' + (','.join(r[1] + '=' + r[2] for r in dup) or 'none')),
            ('LV10.besideDuplicates', len(sdup), 'BESIDE:' + (','.join(r[1] + '=' + r[2] for r in sdup) or 'none')),
            ('LV10.direction', 'HOLDS' if main and not dup else 'FALSIFIED', 'MEASURED:0 equal shapes among the five')]


# amend-24 on the MetaPRL arm (l5/SCORING-METAPRL-L5.md, committed before any figure; selftest ARM64). REPO is a clone of the arm's
# tree; --base its L4-closed sha, --ext the sha scored. LV3's names come from VIR_L5M_CE, LV6's population from VIR_L5M_LV6 (the
# arm's naming; default: every interactive/prim rule statement of virl5_rules, virl5_frame, virl5_ret).
L5M_DEFAULT_LV6 = ('virl5_rules', 'virl5_frame', 'virl5_ret')
L5M_FIVE = ('l5_copy', 'l5_fill', 'l5_compare', 'l5_scan', 'l5_bits')
L5M_SIXTH = 'l5_copy_self'


def metaprll5(repo, base, ext):
    g = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True)
    if not base or not ext or g('cat-file', '-e', ext + '^{commit}').returncode != 0 or g('cat-file', '-e', base + '^{commit}').returncode != 0:
        return [('L5M.src', 0, 'EMPTY')]
    le = g('ls-tree', '-r', '--name-only', ext, 'theories/vir/').stdout.split()
    bn = os.path.basename
    show = lambda p: strip_ml_comments(g('show', ext + ':' + p).stdout)
    l5 = sorted(p for p in le if bn(p).startswith('virl5_') and p.endswith('.ml'))
    txt = {bn(p)[:-3]: show(p) for p in l5}
    diff = g('diff', '--name-only', base, ext).stdout.split()
    rows = [('L5M.files', len(l5), 'MEASURED:virl5_*.ml at ext')]
    l14 = [f for f in diff if re.match(r'theories/vir/virl[1-4]', f)]
    rows.append(('L5M.LV1.files', len(l14), 'MEASURED:virl1-4 files changed base..ext:' + (','.join(l14) or '-')))
    rows.append(('L5M.LV1.direction', 'HOLDS' if not l14 else 'FALSIFIED', 'MEASURED'))
    v4 = [m for m, t in txt.items() if re.search(r'Virl4|virl4_', t)]
    rows.append(('L5M.LV1.namesL4', len(v4), 'BESIDE:virl5 modules naming an L4 module:' + (','.join(v4) or '-')))
    prims = sum(len(re.findall(r'^\s*prim\s', t, re.M)) for t in txt.values())
    fw = sorted(f for f in diff if not f.startswith('theories/vir/'))
    rows += [('L5M.LV2.prims', prims, 'MEASURED:prim rules in virl5_*, comments stripped'),
             ('L5M.LV2.frameworkFiles', len(fw), 'BESIDE:' + (','.join(fw) or '-')),
             ('L5M.LV2.direction', 'HOLDS' if prims == 0 else 'FALSIFIED', 'MEASURED')]
    items = {m: [b for b in MPL_ITEM_RE.split(t) if b.strip()] for m, t in txt.items()}

    def stmt(name):
        for m, bl in items.items():
            for b in bl:
                mm = re.match(r'(interactive|prim)\s+([A-Za-z_][A-Za-z0-9_\']*)\s*:', b)
                if mm and mm.group(2) == name:
                    return m, b
        return None, None
    ce = [n.strip() for n in os.environ.get('VIR_L5M_CE', '').split(',') if n.strip()]
    if ce:
        found = [n for n in ce if stmt(n)[1]]
        rows.append(('L5M.LV3.statements', len(found), ('MEASURED' if len(found) == len(ce) else 'RED') + ':named %s; found %s; "no premise beyond ⊢₂" is an author read (Q)' % (','.join(ce), ','.join('%s.%s' % (stmt(n)[0], n) for n in found) or '-')))
    else:
        rows.append(('L5M.LV3.statements', 0, 'Q:no CE names given'))
    sem = [m for m in txt if m.startswith('virl5_sem')]
    rt = [m for m in txt if m.startswith('virl5_router')]
    rows += [('L5M.LV4.semFiles', len(sem), 'MEASURED:UNREACHED by the arm\'s G7 while 0'),
             ('L5M.LV8.routerFiles', len(rt), 'MEASURED:LV8/LV9 UNREACHED by the arm\'s G6 while 0')]

    def wfrules(pred):
        w = n = 0
        for m, bl in items.items():
            for b in bl:
                mm = re.match(r'(interactive_rw|prim_rw|interactive|prim)\s+([A-Za-z_][A-Za-z0-9_\']*)', b)
                if mm and mm.group(1) in L4M_RULE_KINDS and pred(m, mm.group(2)):
                    n += 1; w += len(L4M_WF_RE.findall(b))
        return w, n
    names6 = [n.strip() for n in os.environ.get('VIR_L5M_LV6', '').split(',') if n.strip()]
    if names6:
        w5, n5 = wfrules(lambda m, r: r in names6)
        src6 = 'the arm\'s named population:' + ','.join(names6)
    else:
        w5, n5 = wfrules(lambda m, r: m in L5M_DEFAULT_LV6)
        src6 = 'DEFAULT: every rule statement of ' + ','.join(L5M_DEFAULT_LV6)
    l2 = sorted(p for p in le if bn(p).startswith('virl2_') and p.endswith('.ml'))
    w2 = n2 = 0
    for p in l2:
        for b in MPL_ITEM_RE.split(show(p)):
            mm = re.match(r'(interactive_rw|prim_rw|interactive|prim)\s+([A-Za-z_][A-Za-z0-9_\']*)', b)
            if mm and mm.group(1) in L4M_RULE_KINDS and mm.group(2) in L4M_Q5_L2:
                n2 += 1; w2 += len(L4M_WF_RE.findall(b))
    aw, an = wfrules(lambda m, r: True)
    rows += [('L5M.LV6.l5Wf', w5, 'MEASURED:' + src6), ('L5M.LV6.l5Rules', n5, 'MEASURED:statements found'),
             ('L5M.LV6.l2Wf', w2, 'MEASURED:Q5\'s L2 six at ext'), ('L5M.LV6.l2Rules', n2, 'MEASURED'),
             ('L5M.LV6.held', 1 if n5 and n2 and w5 * n2 >= w2 * n5 else 0, 'MEASURED:1 iff rate5 >= rate2 (%d/%d vs %d/%d)' % (w5, n5, w2, n2)),
             ('L5M.LV6.allL5', '%d/%d' % (aw, an), 'BESIDE:every rule statement of virl5_*')]
    tr = [(mm.group(1), b) for b in items.get('virl5_triple', []) for mm in [re.match(r'interactive\s+(l5_[A-Za-z0-9_]+?)_(?:triple|cap\d*)\s*:', b)] if mm]
    cp = 0; per = {}
    for r, b in tr:
        prem = re.findall(r'(\[wf\]\s*)?sequent\s*\{(.*?)\}\s*-->', b, re.S)
        cvars = [m.group(1) for w_, body in prem if w_ for m in [re.search(r">-\s*'([A-Za-z_][A-Za-z0-9_]*)\s+in\s+int\s*->\s*int\s*$", body.strip())] if m]
        c = sum(1 for w_, body in prem if not w_ and any(re.search(r"'" + v + r'(?![A-Za-z0-9_])', body) for v in cvars))
        per[r] = per.get(r, 0) + c
        if r in L5M_FIVE:
            cp += c
    rows += [('L5M.LV7.triples', len(tr), 'MEASURED:*_triple and *_cap in virl5_triple'),
             ('L5M.LV7.contentPremises', cp, 'MEASURED:over the five'),
             ('L5M.LV7.direction', 'HOLDS' if tr and cp == 0 else 'FALSIFIED', 'MEASURED')] + \
            [('L5M.LV7.%s' % r, c, 'MEASURED' if r in L5M_FIVE else 'BESIDE') for r, c in sorted(per.items())]
    defs = {}
    for b in items.get('virl5_lib', []):
        mm = re.match(r'define\s+unfold_([A-Za-z0-9_]+)\s*:\s*\S+(?:\{[^}]*\})?\s*<-->\s*(.*)', b, re.S)
        if mm:
            defs[mm.group(1)] = mm.group(2)

    def shape(r):
        seen, todo, parts = set(), [r], []
        while todo:
            x = todo.pop(0)
            if x in seen or x not in defs:
                continue
            seen.add(x); parts.append(defs[x])
            todo += [y for y in re.findall(r'\b(l5_[A-Za-z0-9_]+)', defs[x]) if y in defs and y not in seen]
        body = ' '.join(' '.join(parts).split())
        body = re.sub(r'\b' + re.escape(r) + r'(?=_|\b)', 'R', body)
        body = re.sub(r'venc\{[^}]*\}', 'venc{_}', body)
        body = re.sub(r'\blit[A-Za-z0-9_]*', '_', body)
        body = re.sub(r'\b\d+\b', '_', body)
        bnd = [n for grp in re.findall(r'[;{]\s*((?:[A-Za-z_][A-Za-z0-9_]*\s*,\s*)*[A-Za-z_][A-Za-z0-9_]*)\s*\.', body) for n in re.split(r'\s*,\s*', grp)]
        vs = sorted(set(re.findall(r"'([A-Za-z_][A-Za-z0-9_]*)", body)) | set(bnd))
        if vs:
            order = {v: 'v%d' % (i + 1) for i, v in enumerate(sorted(vs, key=lambda v: re.search(r'(?<!\w)' + re.escape(v) + r'(?!\w)', body).start()))}
            ren = lambda m: order[m.group(1)]
            body = re.sub(r"(?<!\w)(" + "|".join(vs) + r")(?!\w)", ren, body)  # LV10M-ALPHA
        return body
    have = [r for r in L5M_FIVE + (L5M_SIXTH,) if r in defs]
    sh = {r: shape(r) for r in have}
    pairs = [(a, b) for i, a in enumerate(have) for b in have[i + 1:]]
    dup = [(a, b) for a, b in pairs if sh[a] == sh[b] and L5M_SIXTH not in (a, b)]
    sdup = [(a, b) for a, b in pairs if sh[a] == sh[b] and L5M_SIXTH in (a, b)]
    rows += [('L5M.LV10.routines', len(have), 'MEASURED:' + ','.join(have)),
             ('L5M.LV10.duplicates', len(dup), 'MEASURED:' + (','.join(a + '=' + b for a, b in dup) or 'none')),
             ('L5M.LV10.besideDuplicates', len(sdup), 'BESIDE:' + (','.join(a + '=' + b for a, b in sdup) or 'none')),
             ('L5M.LV10.direction', 'HOLDS' if have and not dup else 'FALSIFIED', 'MEASURED')]
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--arm', required=True, choices=['lean', 'metaprl', 'compiler', 'leanbp', 'metaprlbp', 'leanp', 'v3', 'l1', 'v3l1', 'metaprll1', 'w8', 'v3l1m', 'l2', 'l3', 'ind', 'indm', 'metaprll2', 'slangm', 'metaprll3', 'metaprll4', 'l4', 'deflate', 'lv9', 'l5', 'lv10', 'metaprll5', 'surfm', 'vircl', 'mk5', 'vircm', 'mk2', 'mk6'])
    ap.add_argument('--sha')
    ap.add_argument('--compose')
    ap.add_argument('--compose-sha')
    ap.add_argument('--program', default='1', choices=['1', '2', '3'])
    ap.add_argument('--base'); ap.add_argument('--ext'); ap.add_argument('--prefix', default='virp/VIRP')
    ap.add_argument('dir')
    a = ap.parse_args()
    if a.arm == 'v3':
        rows = v3(a.dir, a.base, a.ext, a.prefix)
    elif a.arm == 'v3l1':
        rows = v3l1(a.dir, a.base, a.ext, a.prefix)
    elif a.arm == 'leanp':
        rows = leanp(a.dir)
    elif a.arm == 'l1':
        rows = leanl1(a.dir)
    elif a.arm == 'leanbp':
        rows = leanbp(a.dir)
    elif a.arm == 'w8':
        rows = w8(a.dir, a.base, a.ext, a.prefix)
    elif a.arm == 'l2':
        rows = leanl2(a.dir)
    elif a.arm == 'l3':
        rows = leanl3(a.dir)
    elif a.arm == 'l4':
        rows = leanl4(a.dir)
    elif a.arm == 'mk5':
        rows = mk5(a.dir)
    elif a.arm == 'mk2':
        rows = mk2(a.dir)
    elif a.arm == 'mk6':
        rows = mk6(a.dir)
    elif a.arm == 'vircm':
        rows = vircm(a.dir)
    elif a.arm == 'vircl':
        rows = vircl(a.dir)
    elif a.arm == 'deflate':
        rows = deflate(a.dir)
    elif a.arm == 'lv9':
        rows = lv9(a.dir)
    elif a.arm == 'l5':
        rows = leanl5(a.dir)
    elif a.arm == 'lv10':
        rows = lv10(a.dir)
    elif a.arm == 'metaprll5':
        rows = metaprll5(a.dir, a.base, a.ext)
    elif a.arm == 'ind':
        rows = leanind(a.dir)
    elif a.arm == 'metaprll2':
        rows = metaprll2(a.dir, a.base, a.ext)
    elif a.arm == 'metaprll3':
        rows = metaprll3(a.dir, a.base, a.ext)
    elif a.arm == 'metaprll4':
        rows = metaprll4(a.dir, a.base, a.ext)
    elif a.arm == 'surfm':
        rows = surfm(a.dir, a.base, a.ext)
    elif a.arm == 'slangm':
        rows = slangm(a.dir, a.base, a.ext)
    elif a.arm == 'indm':
        rows = indm(a.dir, a.base, a.ext)
    elif a.arm == 'v3l1m':
        rows = v3l1m(a.dir, a.base, a.ext)
    elif a.arm == 'metaprll1':
        rows = metaprll1(a.dir)
    elif a.arm == 'metaprlbp':
        rows = metaprlbp(a.dir)
    elif a.arm == 'compiler':
        rows = compiler(a.dir, a.sha or 'HEAD', a.compose, a.compose_sha)
    else:
        rows = lean(a.dir, a.program) if a.arm == 'lean' else metaprl(a.dir, '' if a.program == '1' else a.program)
    for c, v, s in rows:
        print(f'{a.arm}\t{c}\t{v}\t{s}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
