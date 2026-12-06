import sys, json
path = sys.argv[1]
rows = []
for ln in open(path, encoding="utf-8", errors="replace").read().splitlines():
    if not ln.strip(): continue
    N,t,s,a,x,y = [int(z) for z in ln.split(";")]
    m = N + 1 - t
    assert m % s == 0, "s does not divide order"
    a4 = a % N
    a6 = (y*y - x*x*x - a4*x) % N
    assert (y*y - (x*x*x + a4*x + a6)) % N == 0
    disc = (4*a4**3 + 27*a6**2) % N
    assert disc != 0
    discInv = pow(disc, -1, N)
    rows.append({"n": N, "s": s, "t": t, "a4": a4, "a6": a6, "x": x, "y": y, "discInv": discInv})
print("rows:", len(rows))
for i in range(len(rows)-1):
    print("chain", i, rows[i]["s"] == rows[i+1]["n"])
json.dump(rows, open(path.replace(".txt","_rows.json"), "w"), indent=0)
print("saved", path.replace(".txt","_rows.json"))