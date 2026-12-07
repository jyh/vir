"""row 837 (PREDICTIONS-T-LIVELOAD): construct the REFUSAL plant ip_st.O0.ll from probes/dnrules/ip.O0.ll by inserting ONE store
to the slot %a in block cond.true8, so a's load %7 (in for.body) is stale at cond.end10's entry on that path only. Valid C cannot
give clang -O0 this shape for a promoted slot (the read and the write would be unsequenced), so the plant is constructed, never
compiled. B4 must REFUSE it. usage (from brownfield/): python3 -I probes/liveload/mk_plant.py   (refuses unless the anchor is unique)"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, '..', 'dnrules', 'ip.O0.ll')).read()
anchor = '  %9 = load i32, ptr %e, align 4, !dbg !47\n'
if src.count(anchor) != 1:
    raise SystemExit('mk_plant: the anchor occurs %d times' % src.count(anchor))
out = src.replace(anchor, anchor + '  store i32 7, ptr %a, align 4\n')
open(os.path.join(HERE, 'ip_st.O0.ll'), 'x').write(out)
print('mk_plant: wrote ip_st.O0.ll (%d bytes; one line added to ip.O0.ll)' % len(out))
