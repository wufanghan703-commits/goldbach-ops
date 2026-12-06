import ast, re, sys
path = r'D:\CR400BF-5033\goldbach-env\ecpp\c316.txt'
lines = open(path, encoding='utf-8', errors='replace').read().splitlines()
steps, cur = [], None
keys = ('N','t','s','a','D','m','q','E','P')
for ln in lines:
    t = ln.strip()
    hdr = re.fullmatch(r'\[(\d+)\]', t)
    if hdr:
        if cur: steps.append(cur)
        cur = {'idx': int(hdr.group(1))}
        continue
    m = re.match(r'([A-Za-z]+)\s*=\s*(.*)$', t)
    if m and cur is not None and m.group(1) in keys:
        cur[m.group(1)] = m.group(2).replace('^','**').strip()
if cur: steps.append(cur)
print('steps parsed:', len(steps))
def val(s):
    try: return int(s)
    except Exception: return ast.literal_eval(s)
def on_curve(N,a4,a6,P):
    x,y = P[0],P[1]
    return (y*y - (x*x*x + a4*x + a6)) % N == 0
def mul(k,P,a4,N):
    # affine double-and-add over Z/N
    if k == 0: return None
    R = None
    Q = P
    while k:
        if k & 1:
            if R is None: R = Q
            else:
                x1,y1 = R; x2,y2 = Q
                if x1 == x2 and (y1 + y2) % N == 0: R = None
                else:
                    if x1 == x2:
                        lam = (3*x1*x1 + a4) * pow(2*y1, -1, N) % N
                    else:
                        lam = (y2 - y1) * pow(x2 - x1, -1, N) % N
                    x3 = (lam*lam - x1 - x2) % N
                    R = (x3, (lam*(x1 - x3) - y1) % N)
        x1,y1 = Q; lam = (3*x1*x1 + a4) * pow(2*y1, -1, N) % N
        x3 = (lam*lam - 2*x1) % N
        Q = (x3, (lam*(x1 - x3) - y1) % N)
        k >>= 1
    return R
ok = bad = 0
for st in steps:
    try:
        N = val(st['N']); m = val(st['m']); q = val(st['q'])
        E = val(st['E']); P = tuple(val(st['P']))
        a4, a6 = E[0], E[1]
        c1 = on_curve(N,a4,a6,P)
        Pt = mul(m//q, P, a4, N)
        c2 = Pt is not None
        s = 'OK ' if (c1 and c2) else 'FAIL'
        if c1 and c2: ok += 1
        else: bad += 1
        print(st['idx'], s, 'on_curve', c1, 'q·P≠O', c2, 'Nbits', N.bit_length())
    except Exception as e:
        bad += 1
        print(st.get('idx'), 'ERR', type(e).__name__, str(e)[:80])
print('summary: ok', ok, 'bad', bad)