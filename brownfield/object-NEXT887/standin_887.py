"""STATUS-vir row 887: STAND-INS for T's MECHANICAL refusals (row 834's form): none is an object of record, each is named,
each substitution must match exactly the stated number of times. They measure how deep the first MEMORY refusal sits.
usage: python3 -I standin_887.py <obj dir>   (writes <name>__S<k>.c files, cumulative: S2 includes S1, ...)"""
import os
import sys

O = sys.argv[1]


def apply(src, subs):
    for why, old, new, n in subs:
        if src.count(old) != n:
            sys.exit(f'REFUSED: stand-in {why!r} matches {src.count(old)} times, not {n}')
        src = src.replace(old, new)
    return src


PLANS = {
    'cjson_minify_v1710': [
        ('S1 ret void -> ret i32 0 (the result ignored)', [
            ('S1a', 'void cJSON_Minify(char *json)', 'int cJSON_Minify(char *json)', 1),
            ('S1b', '        return;\n', '        return 0;\n', 1),
            ('S1c', "    *into = '\\0';\n}", "    *into = '\\0';\n    return 0;\n}", 1)]),
        ('S2 C `!` on a conjunction -> `== 0` (clang -O0 writes `!` as xor i1 true)', [
            ('S2a', "!((*json == '*') && (json[1] == '/'))", "(((*json == '*') && (json[1] == '/')) == 0)", 1)]),
    ],
    'musl_inet_pton_v117': [
        ('S1 the static helper hexval inlined as an expression (its unsigned arithmetic kept)', [
            ('S1a', '(d=hexval(s[j]))>=0',
             "(d=(((unsigned)s[j]-'0'<10) ? (int)((unsigned)s[j]-'0') : "
             "((((unsigned)s[j]|32)-'a'<6) ? (int)(((unsigned)s[j]|32)-'a'+10) : -1)))>=0", 1),
            ('S1b', "static int hexval(unsigned c)\n{\n\tif (c-'0'<10) return c-'0';\n\tc |= 32;\n"
                    "\tif (c-'a'<6) return c-'a'+10;\n\treturn -1;\n}\n", '', 1)]),
        ('S2 d initialised at its declaration (T\'s definedness reads the short-circuit `j<4 && (d=…)` path as undefined)', [
            ('S2a', '\tint i, j, v, d, brk=-1, need_v4=0;\n', '\tint i, j, v, d=0, brk=-1, need_v4=0;\n', 1)]),
        ('S3 isdigit -> musl\'s own macro form ((unsigned)(a)-\'0\') < 10', [
            ('S3a', 'isdigit(s[j])', "((unsigned)(s[j])-'0') < 10", 1)]),
        ('S4 the errno store dropped', [
            ('S4a', '\t\terrno = EAFNOSUPPORT;\n', '', 1)]),
        ('S5 memmove -> a backward element loop (dest above src: the same result on overlap)', [
            ('S5a', '\t\tmemmove(ip+brk+7-i, ip+brk, 2*(i+1-brk));\n',
             '\t\tfor (j=i-brk; j>=0; j--) ip[brk+7-i+j] = ip[brk+j];\n', 1)]),
        ('S6 the recursive IPv4-tail call dropped (need_v4 returns 1 unparsed: a MEASUREMENT stand-in only)', [
            ('S6a', '\tif (need_v4 && inet_pton(AF_INET, (void *)s, a-4) <= 0) return 0;\n', '', 1)]),
    ],
}
for name, steps in PLANS.items():
    src = open(os.path.join(O, name + '.c'), encoding='utf-8').read()
    for k, (label, subs) in enumerate(steps, start=1):
        src = apply(src, subs)
        p = os.path.join(O, f'{name}__S{k}.c')
        with open(p, 'w', encoding='utf-8') as f:
            f.write(f'/* STAND-IN, NOT AN OBJECT OF RECORD (row 887): {name} with S1..S{k}; S{k}: {label} */\n' + src)
        print(f'{name}__S{k}.c  {label}')
