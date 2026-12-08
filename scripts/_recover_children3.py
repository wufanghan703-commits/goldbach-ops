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
matches = {}; files = 0; binders_total = 0; leftover = set(ids)
for dirpath, dirnames, filenames in os.walk(os.path.join(MAIN, "lean", "Conjectures")):
    for fn in filenames:
        if not fn.endswith(".lean"): continue
        p = os.path.join(dirpath, fn)
        try: text = io.open(p, encoding="utf-8-sig").read()
        except Exception: continue
        if "theorem Conjectures." not in text: continue
        files += 1
        for m in re.finditer(r"theorem\s+(Conjectures\.[A-Za-z0-9_.\'₀-₉]+)", text):
            name = m.group(1); i = m.end(); idx = 0
            while True:
                while i < len(text) and text[i] in " \t\r\n": i += 1
                if i < len(text) and text[i] in "([{":
                    oc = text[i]; cc = {"(": ")", "[": "]", "{": "}"}[oc]
                    j = fm(text, i, oc, cc)
                    if j < 0: break
                    b = text[i:j+1]; i = j + 1; idx += 1
                    typ = split_binder(b)
                    if typ is None: continue
                    binders_total += 1
                    for cand in (strip_one(typ), typ):
                        k = h(cand)
                        if k in leftover:
                            leftover.discard(k)
                            matches[k] = {"file": os.path.relpath(p, MAIN), "theorem": name, "binder_index": idx,
                                          "statement": cand, "points": ids[k]["points"],
                                          "zh": ids[k].get("plain_statement", {}).get("zh", "")}
                            break
                else: break
print("files:", files, "binders:", binders_total, "matched:", len(matches), "unmatched pool:", len(leftover))
io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\child_stmts2.json", "w", encoding="utf-8").write(json.dumps(matches, ensure_ascii=False, indent=1))
for k, v in sorted(matches.items(), key=lambda kv: kv[1]["points"])[:5]:
    print(v["points"], k, v["file"], "#", v["binder_index"], "|", v["statement"][:90])
