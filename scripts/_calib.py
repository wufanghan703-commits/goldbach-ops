import json, hashlib, io, sys
sys.stdout = io.TextIOWrapper(sys.stdout.buffer, encoding='utf-8', errors='replace')
def load_any(p):
    raw = open(p, 'rb').read()
    if raw.startswith(b'\xff\xfe') or raw.startswith(b'\xfe\xff'):
        return json.loads(raw.decode('utf-16'))
    for enc in ('utf-8-sig', 'utf-8'):
        try:
            return json.loads(raw.decode(enc))
        except UnicodeDecodeError:
            continue
    raise SystemExit('cannot decode ' + p)

CAT = load_any(r'D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\cat_goldbach.json')
G = json.load(open(r'D:\CR400BF-5033\工具\dsh-data\default-workspace\gb2\research\gaps.json', encoding='utf-8'))
cat = {g['id']: g for g in CAT['gaps']}
print('catalogue gaps', len(cat), 'proved', sum(1 for g in cat.values() if g['proved']))
gs = {g['id']: g for g in G['gaps']}
common = [i for i in gs if i in cat]
print('gaps.json', len(gs), 'common with catalogue', len(common))

def h(s):
    return hashlib.sha256(s.encode('utf-8')).hexdigest()

convs = {
  'raw': lambda st, pl: st,
  'strip': lambda st, pl: st.strip(),
  'goldbach_nl': lambda st, pl: 'goldbach\n' + st,
  'goldbach_nl_strip': lambda st, pl: 'goldbach\n' + st.strip(),
  'plain': lambda st, pl: pl,
  'plain_strip': lambda st, pl: pl.strip(),
}
score = {k: 0 for k in convs}
tested = 0
for i in common[:200]:
    st = gs[i]['statement']; pl = gs[i].get('plain_statement', '')
    target = cat[i]['statement_sha256']
    tested += 1
    for k, f in convs.items():
        try:
            if h(f(st, pl)) == target: score[k] += 1
        except Exception:
            pass
print('tested', tested, score)
# show one example
i = common[0]
print('example id', i)
print('stmt[:160]', gs[i]['statement'][:160])
print('target', cat[i]['statement_sha256'])
for k, f in convs.items():
    print(k, h(f(gs[i]['statement'], gs[i].get('plain_statement', '')))[:24])
