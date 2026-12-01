import io, json, re, hashlib, os, glob, collections
ROOT = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs"
CONC = os.path.join(ROOT, "lean", "Conjectures")
def norm(s):
    s = s.strip()
    changed = True
    while changed and s.startswith("(") and s.endswith(")"):
        changed = False; d = 0
        for i, ch in enumerate(s):
            if ch == "(": d += 1
            elif ch == ")":
                d -= 1
                if d == 0:
                    if i == len(s) - 1: s = s[1:-1].strip(); changed = True
                    break
    return s
def unwrap_by(t):
    t = t.strip()
    if t.startswith("by"):
        m = re.search(r"\bexact\b", t)
        if m: return t[m.end():].strip()
    return t
def variants(s):
    out = set()
    for base in (s, norm(s)):
        out.add(base); out.add(re.sub(r"\s+", " ", base)); out.add(re.sub(r"\s+", "", base))
    return out
def key(s): return hashlib.sha256(("goldbach\n" + s).encode()).hexdigest()[:24]
def split_top_colon(s):
    d = 0
    for i, ch in enumerate(s):
        if ch in "([{": d += 1
        elif ch in ")]}": d -= 1
        elif ch == ":" and d == 0: return s[:i], s[i+1:]
    return s, ""
def parse(text):
    m = re.search(r"theorem\s+Conjectures\.[A-Za-z0-9_.]+\s*", text)
    if not m: return None
    i = m.end(); n = len(text)
    items = []
    while i < n:
        while i < n and text[i] in " \t\r\n": i += 1
        if i >= n: break
        ch = text[i]
        if ch in "({[":
            open_ch = ch; close_ch = {"(": ")", "{": "}", "[": "]"}[ch]
            d = 0; start = i
            while i < n:
                if text[i] == open_ch: d += 1
                elif text[i] == close_ch:
                    d -= 1
                    if d == 0: i += 1; break
                i += 1
            items.append(text[start:i])
            while i < n and text[i] in " \t\r\n": i += 1
            if i < n and text[i] == ",": i += 1
            continue
        if ch == ":": break
        # unexpected token (e.g. binder without parens) - consume to next binder
        j = i
        while j < n and text[j] not in "({[": j += 1
        i = j
    prem = []
    for it in items:
        inner = it[1:-1].strip()
        name_part, typ = split_top_colon(inner)
        if typ.strip(): prem.append(unwrap_by(typ.strip()))
    j = text.find(":= by", i)
    concl = text[i+1:j if j > 0 else len(text)].strip()
    return prem, norm(concl)
task_stmts = set()
for path in glob.glob(os.path.join(CONC, "**", "Task*.lean"), recursive=True):
    try: t = io.open(path, encoding="utf-8").read()
    except Exception: continue
    r = parse(t)
    if not r: continue
    prem, c = r
    if prem: continue
    task_stmts |= variants(c)
print("unconditional task statements:", len(task_stmts))
avail = json.loads(io.open("tasks_now3.out", encoding="utf-16").read())["tasks"]
pts = {t["id"]: t["points"] for t in avail}
avail_hex = {t["id"].split("-")[-1]: t["id"] for t in avail if t["id"].startswith("L-goldbach-cut-")}
concl = json.loads(io.open("concl_hits.json", encoding="utf-8").read())
rows = []
for hx, meta in concl.items():
    tid = "L-goldbach-cut-" + hx
    if tid not in pts: continue
    fp = os.path.join(ROOT, meta["file"])
    if not os.path.exists(fp): continue
    r = parse(io.open(fp, encoding="utf-8").read())
    if not r: continue
    prem, c = r
    proven = av = 0; ids = []
    for p in prem:
        if any(v in task_stmts for v in variants(p)): proven += 1; continue
        hit = None
        for v in variants(p):
            k = key(v)
            if k in avail_hex: hit = avail_hex[k]; break
        if hit: av += 1; ids.append(hit)
    rows.append(dict(id=tid, pts=pts[tid], nprem=len(prem), proven=proven, avail=av, unknown=len(prem)-proven-av, file=os.path.basename(meta["file"]), ids=ids))
rows.sort(key=lambda r: (r["unknown"], -r["proven"], -r["pts"]))
print("parents:", len(rows))
print("nprem dist (top):", sorted(collections.Counter(r["nprem"] for r in rows).items())[:8], "... max", max(r["nprem"] for r in rows))
print("unknown==0:", sum(1 for r in rows if r["unknown"] == 0), " unknown<=1:", sum(1 for r in rows if r["unknown"] <= 1), " proven>0:", sum(1 for r in rows if r["proven"] > 0))
print("unknown dist small:", [(k, v) for k, v in sorted(collections.Counter(r["unknown"] for r in rows).items()) if k <= 6])
with io.open("parent_distance.tsv", "w", encoding="utf-8") as f:
    f.write("id\tpoints\tnprem\tproven\tavailable\tunknown\tfile\tavailable_premise_ids\n")
    for r in rows:
        f.write("%s\t%d\t%d\t%d\t%d\t%d\t%s\t%s\n" % (r["id"], r["pts"], r["nprem"], r["proven"], r["avail"], r["unknown"], r["file"], " ".join(r["ids"])))
for r in rows[:8]:
    print(r["id"], "pts", r["pts"], "prem", r["nprem"], "proven", r["proven"], "avail", r["avail"], "unknown", r["unknown"], r["ids"][:2])
