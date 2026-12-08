import ast, re, sys, json
path = sys.argv[1] if len(sys.argv) > 1 else r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\exp60.txt"
lines = open(path, encoding="utf-8", errors="replace").read().splitlines()
steps, cur = [], None
keys = ("N","t","s","a","D","m","q","E","P")
for ln in lines:
    s = ln.strip()
    h = re.fullmatch(r"\[(\d+)\]", s)
    if h:
        if cur: steps.append(cur)
        cur = {"idx": int(h.group(1))}
        continue
    mm = re.match(r"([A-Za-z]+)\s*=\s*(.*)$", s)
    if mm and cur is not None and mm.group(1) in keys:
        cur[mm.group(1)] = mm.group(2).replace("^","**").strip()
if cur: steps.append(cur)
def val(x):
    try: return int(x)
    except Exception: return ast.literal_eval(x)
def inv(a, n): return pow(a % n, -1, n)
rows = []
for st in steps:
    N = val(st["N"]); E = val(st["E"]); P = val(st["P"])
    a4, a6 = E[0], E[1]; x, y = P[0], P[1]
    disc = (4*(a4**3) + 27*(a6**2)) % N
    assert disc != 0, "singular curve"
    discInv = inv(disc, N)
    assert (y*y - (x**3 + a4*x + a6)) % N == 0, "point not on curve"
    assert (disc*discInv) % N == 1, "discInv wrong"
    rows.append({"n": N, "a4": a4, "a6": a6, "x": x, "y": y, "discInv": discInv, "q": val(st["q"])})
print("rows:", len(rows))
out = {r["n"].bit_length() for r in rows}; print("n-bits:", sorted(out, reverse=True)[:5], "...", min(out))
print("all checks: on-curve ok, discInv ok")
json.dump(rows, open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\rows60.json","w"), indent=0)
print("saved rows60.json")