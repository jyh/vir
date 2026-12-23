"""poison_census.py (STATUS-vir row 735, PREDICTIONS-HARDENED-KJ-0 HK1): per-block census of a T dispatcher term: loads, `--poison-join` statements, and each load's operand text.
usage: python3 -I tools/poison_census.py <TL file> <def name>"""
import sys, re

src = open(sys.argv[1]).read()
name = sys.argv[2]
i = src.index('def ' + name + ' : Code :=')
body = src[src.index('(', i):]

def parse(s, k):
    # returns (node, next) ; node = ('(', [children...]) or token string
    assert s[k] == '('
    k += 1
    kids = []
    tok = ''
    while True:
        ch = s[k]
        if ch == '(':
            if tok.strip():
                kids.append(tok.strip()); tok = ''
            node, k = parse(s, k)
            kids.append(node)
            continue
        if ch == ')':
            if tok.strip():
                kids.append(tok.strip())
            return ('P', kids), k + 1
        if ch == '[':
            if tok.strip():
                kids.append(tok.strip()); tok = ''
            # list: parse elements until ]
            k += 1
            elems = []
            while True:
                while s[k] in ' ,\n':
                    k += 1
                if s[k] == ']':
                    k += 1
                    break
                node, k = parse(s, k)
                elems.append(node)
            kids.append(('L', elems))
            continue
        tok += ch
        k += 1

tree, _ = parse(body, 0)

def text(n):
    if isinstance(n, str):
        return n
    if n[0] == 'L':
        return '[' + ', '.join(text(e) for e in n[1]) + ']'
    return '(' + ' '.join(text(e) for e in n[1]) + ')'

def head(n):
    return n[1][0] if not isinstance(n, str) and n[0] == 'P' and n[1] and isinstance(n[1][0], str) else None

def walk(n, out):
    if isinstance(n, str):
        return
    if n[0] == 'P':
        h = n[1][0] if n[1] and isinstance(n[1][0], str) else ''
        if h.split() == ['.letOp', '.load']:
            out.append(('load', text(n[1][1])))
        if h == '.letE' and len(n[1]) > 1 and head(n[1][1]) == '.ite':
            t = text(n[1][1][1][1])
            if '255' in t:
                out.append(('poison', t))
        for c in n[1]:
            walk(c, out)
    else:
        for c in n[1]:
            walk(c, out)

# the chain: (.ite (.prim .eq [(.fst (.var 0)), (.const (.int k))]) BLOCK REST)
k = 0
n = tree
while True:
    if head(n) == '.ite' and 'eq' in text(n[1][1]) and '(.fst (.var 0))' in text(n[1][1]):
        test = text(n[1][1])
        tag = re.search(r'\.int (\d+)', test).group(1)
        blk = n[1][2]
        out = []
        walk(blk, out)
        nl = sum(1 for o in out if o[0] == 'load')
        npz = sum(1 for o in out if o[0] == 'poison')
        print(f'block {tag}: loads={nl} poison={npz}')
        for o in out:
            print('   ', o[0], o[1][:160])
        n = n[1][3]
        k += 1
    else:
        out = []
        walk(n, out)
        print(f'default: loads={sum(1 for o in out if o[0]=="load")} poison={sum(1 for o in out if o[0]=="poison")} text={text(n)[:120]}')
        break
