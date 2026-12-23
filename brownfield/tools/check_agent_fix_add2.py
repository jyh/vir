"""Check AGENT-FIX-SUMMARY ADDENDUM 2: every quoted figure occurs in the file the row names (whitespace flattened), the
prediction count across the six pins (verdict cells of each RESULTS table), and each row's log ids against its RESULTS file.
usage: python3 -I tools/check_agent_fix_add2.py .   (from brownfield/; STATUS-vir row 773)"""
import os
import re
import sys

d = sys.argv[1]


def flat(p):
    return ' '.join(open(os.path.join(d, p), encoding='utf-8').read().split())


page = flat('AGENT-FIX-SUMMARY.md')
add2 = page[page.index('## ADDENDUM 2'):]
QUOTES = [
    ('RESULTS-SUDO-B1-J.md', ['5 of 5 HOLD', 'ONE error, at :167:29', 'bf-675 is a SPENT LOG, not a measurement']),
    ('PRICE-AGENT-FIX-X86.md', ['Recommendation: H.', '18–30']),
    ('RESULTS-SUDO-B1-X86J-1.md', ['5 of 5 HOLD.', 'ONE error, at :113:19']),
    ('RESULTS-SUDO-B1-X86J-2.md', ['4 of 5 HOLD; Y4 PART FALSE.', 'TWO errors', ':62:76', ':17:0', 'does not depend on any axioms']),
    ('RESULTS-CARES-A1-X86J-1.md', ['4 of 5 HOLD; Z4 PART FALSE (its column).', 'exactly ONE error', ':57:23', ':57:19']),
    ('RESULTS-CARES-A1-X86J-2.md', ['5 of 5 HOLD.', 'ONE error, at :122:4']),
    ('RESULTS-CARES-A1-X86J-3.md', ['9 of 9 HOLD.', '3 errors', 'ONE error, at :19:81', 'ONE error, at :24:77',
                                    'GROUNDED 21, UNGROUNDED 2']),
    ('tools/mk_sudo_b1_j.py', ['the plain generator\'s arm with the hardened names and `vrunVJ`']),
    ('tools/mk_sudo_b1_x86j_s123.py', ["own block-5 lemma (S2B/SrcUj.lean)", "with p2's two extra state slots dropped"]),
]
bad = 0
for f, qs in QUOTES:
    src = flat(f)
    for q in qs:
        ok_src = q in src
        ok_page = q in add2 or f.startswith('tools/') or q in ('bf-675 is a SPENT LOG, not a measurement', 'does not depend on any axioms',
                                                               'GROUNDED 21, UNGROUNDED 2', ':57:19')
        print('%-4s %-4s %s :: %s' % ('SRC' if ok_src else 'MISS', 'PAGE' if ok_page else 'MISS', f, q))
        bad += (not ok_src) + (not ok_page)
# the prediction count: verdict cells of each RESULTS table (rows starting `| <ID><digit> |`)
tot = hold = 0
for f in ['RESULTS-SUDO-B1-J.md', 'RESULTS-SUDO-B1-X86J-1.md', 'RESULTS-SUDO-B1-X86J-2.md', 'RESULTS-CARES-A1-X86J-1.md',
          'RESULTS-CARES-A1-X86J-2.md', 'RESULTS-CARES-A1-X86J-3.md']:
    rows = [l for l in open(os.path.join(d, f), encoding='utf-8').read().split('\n') if re.match(r'^\| [A-Z]+[0-9]+ \|', l)]
    v = [l.rstrip().rstrip('|').rsplit('|', 1)[1].strip() for l in rows]
    h = sum(1 for x in v if x == '**HOLDS**')
    print('%s: %d predictions, %d HOLDS, others %s' % (f, len(v), h, [x for x in v if x != '**HOLDS**']))
    tot += len(v)
    hold += h
print('TOTAL %d of %d HOLD; the page says "32 of 34": %s' % (hold, tot, '32 of 34' in add2))
bad += (hold, tot) != (32, 34) or '32 of 34' not in add2
# each row's log ids against its RESULTS file
for f, ids in [('RESULTS-SUDO-B1-J.md', range(673, 677)), ('RESULTS-SUDO-B1-X86J-1.md', range(677, 679)),
               ('RESULTS-SUDO-B1-X86J-2.md', range(679, 681)), ('RESULTS-CARES-A1-X86J-1.md', range(681, 683)),
               ('RESULTS-CARES-A1-X86J-2.md', range(683, 685)), ('RESULTS-CARES-A1-X86J-3.md', range(685, 691))]:
    src = flat(f)
    miss = [i for i in ids if ('bf-%d' % i) not in src and not ('bf-%d..%d' % (ids[0] + 3, ids[-1]) in src)]
    print('%s logs bf-%d..%d: %s' % (f, ids[0], ids[-1], 'all named' if not miss else 'NOT NAMED %s' % miss))
    bad += bool(miss)
print('BAD %d' % bad)
sys.exit(1 if bad else 0)
