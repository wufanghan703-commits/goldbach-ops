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
    seen = []
    for v in out:
        if v not in seen: seen.append(v)
    return seen
hits = {}; files = 0; concls = 0
leftover = set(ids)
for dirpath, dirnames, filenames in os.walk(os.path.join(MAIN, "lean", "Conjectures")):
    for fn in filenames:
        if not fn.endswith(".lean"): continue
        p = os.path.join(dirpath, fn)
        try: text = io.open(p, encoding="utf-8-sig").read()
        except Exception: continue
        if "theorem Conjectures." not in text: continue
        files += 1
        for m in re.finditer(r"theorem\s+(Conjectures\.[A-Za-z0-9_.\'₀-₉]+)", text):
            name = m.group(1); i = m.end()
            # skip binders
            while True:
                while i < len(text) and text[i] in " \t\r\n": i += 1
                if i < len(text) and text[i] in "([{":
                    oc = text[i]; cc = {"(": ")", "[": "]", "{": "}"}[oc]
                    j = fm(text, i, oc, cc)
                    if j < 0: break
                    i = j + 1
                else: break
            while i < len(text) and text[i] in " \t\r\n": i += 1
            if i >= len(text) or text[i] != ":": continue
            i += 1
            start = i; d = 0
            while i < len(text):
                c = text[i]
                if c in "([{": d += 1
                elif c in ")]}": d -= 1
                elif d == 0 and text.startswith(":=", i): break
                i += 1
            st = text[start:i].strip(); concls += 1
            for v in variants(st):
                k = h(v)
                if k in leftover:
                    leftover.discard(k)
                    hits[k] = {"file": os.path.relpath(p, MAIN), "theorem": name, "statement": v, "points": ids[k]["points"]}
                    break
print("files:", files, "conclusions:", concls, "hits:", len(hits))
io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\concl_hits.json", "w", encoding="utf-8").write(json.dumps(hits, ensure_ascii=False, indent=1))
for k, v in sorted(hits.items(), key=lambda kv: kv[1]["points"])[:10]:
    print(v["points"], k, v["theorem"], "|", v["statement"][:100])
