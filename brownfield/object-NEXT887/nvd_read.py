"""Print each NVD record's id, English description and reference URLs (data, read as data)."""
import json
import sys

for p in sys.argv[1:]:
    d = json.load(open(p, encoding='utf-8'))
    for v in d.get('vulnerabilities', []):
        c = v['cve']
        desc = [x['value'] for x in c.get('descriptions', []) if x.get('lang') == 'en']
        print('==', c['id'], c.get('published', '')[:10])
        print('  ', desc[0] if desc else '(none)')
        for r in c.get('references', []):
            print('   ref', r['url'])
