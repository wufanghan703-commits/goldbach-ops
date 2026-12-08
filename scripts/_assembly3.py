import io, os, re, hashlib, json
MAIN = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs"
pool = json.load(io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\tasks_now2.out", encoding="utf-8-sig"))
ids = {t["id"].rsplit("-", 1)[-1]: t for t in pool["tasks"] if t["id"].startswith("L-goldbach-cut-")}
def h(s): return hashlib.sha256(("goldbach\n" + s).encode("utf-8")).hexdigest()[:24]
def fm(text, j, oc, cc):
    d = 0; k = j
    while k < len(text):
        c = text[k]
        if c == oc: d += 1
        elif c == cc:
            d -= 1
            if d == 0: return k
        k += 1
    return -1
def split_binder(b):
    inner = b[1:-1].strip(); d = 0
    for i, c in enumerate(inner):
        if c in "([{": d += 1
        elif c in ")]}": d -= 1
        elif c == ":" and d == 0: return inner[i+1:].strip()
    return None
def strip_one(t):
    t = t.strip()
    if len(t) > 1 and t[0] == "(" and t[-1] == ")":
        d = 0
        for i, c in enumerate(t):
            if c == "(": d += 1
            elif c == ")":
                d -= 1
                if d == 0: return t[1:-1] if i == len(t) - 1 else t
    return t
def variants(t):
    t = t.strip(); out = [t, strip_one(t)]
    ws = re.sub(r"\s+", " ", t); out += [ws, strip_one(ws)]
    out.append(re.sub(r"\s+", "", t)); out.append(re.sub(r"\s+", "", strip_one(t)))
    seen=[]
    for v in out:
        if v not in seen: seen.append(v)
    return seen
def parse_file(text):
    res = []
    for m in re.finditer(r"theorem\s+(Conjectures\.[A-Za-z0-9_.\'₀-₉]+)", text):
        name = m.group(1); i = m.end(); idx = 0; prem = []
        while True:
            while i < len(text) and text[i] in " \t\r\n": i += 1
            if i < len(text) and text[i] in "([{":
                oc = text[i]; cc = {"(": ")", "[": "]", "{": "}"}[oc]
                j = fm(text, i, oc, cc)
                if j < 0: break
                b = text[i:j+1]; i = j + 1; idx += 1
                typ = split_binder(b)
                if typ is not None: prem.append((idx, typ))
            else: break
        while i < len(text) and text[i] in " \t\r\n": i += 1
        if i >= len(text) or text[i] != ":": continue
        i += 1; start = i; d = 0
        while i < len(text):
            c = text[i]
            if c in "([{": d += 1
            elif c in ")]}": d -= 1
            elif d == 0 and text.startswith(":=", i): break
            i += 1
        res.append((name, prem, text[start:i].strip()))
    return res
# pass 1: collect unconditional conclusions from Task files only (real accepted proofs)
uncond = {}
for dirpath, dirnames, filenames in os.walk(os.path.join(MAIN, "lean", "Conjectures")):
    for fn in filenames:
        if not (fn.startswith("Task") and fn.endswith(".lean")): continue
        p = os.path.join(dirpath, fn)
        try: text = io.open(p, encoding="utf-8-sig").read()
        except Exception: continue
        for name, prem, st in parse_file(text):
            if not prem:
                for v in variants(st):
                    uncond.setdefault(h(v), (os.path.relpath(p, MAIN), name, v))
print("Task-file unconditional statements:", len(uncond))
# pass 2: for each Cut file, check premises
cands = []
nr = 0
for dirpath, dirnames, filenames in os.walk(os.path.join(MAIN, "lean", "Conjectures", "Cuts")):
    for fn in filenames:
        if not fn.endswith(".lean"): continue
        p = os.path.join(dirpath, fn)
        try: text = io.open(p, encoding="utf-8-sig").read()
        except Exception: continue
        for name, prem, st in parse_file(text):
            if not prem: continue
            nr += 1
            hit_ok = 0; miss = 0
            for idx, typ in prem:
                if any(h(v) in uncond for v in variants(typ)): hit_ok += 1
                else: miss += 1
            if miss == 0:
                for v in variants(st):
                    k = h(v)
                    if k in ids:
                        cands.append({"task": "L-goldbach-cut-" + k, "points": ids[k]["points"],
                                      "file": os.path.relpath(p, MAIN), "theorem": name,
                                      "premises": len(prem), "statement": v})
                        break
print("cut theorems:", nr, "fully-proven-premise candidates that are available tasks:", len(cands))
for c in sorted(cands, key=lambda c: -c["points"])[:20]:
    print(c["points"], c["task"], c["file"].replace("\\","/"), c["theorem"], "premises", c["premises"])
json.dump(cands, io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\assembly_cands.json","w",encoding="utf-8"), ensure_ascii=False, indent=1)
