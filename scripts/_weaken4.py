import re, pathlib, json
ROOT = pathlib.Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs\lean\Conjectures")
def strip_outer(s):
    s=s.strip()
    while len(s)>=2 and s[0]=="(" and s[-1]==")":
        d=0; ok=True
        for i,ch in enumerate(s):
            if ch=="(": d+=1
            elif ch==")":
                d-=1
                if d==0 and i!=len(s)-1: ok=False; break
        if not ok: break
        s=s[1:-1].strip()
    return s
def peel(s):
    """return (guards, body) where guards are binder constraints like 'V ≤ 999999'"""
    s=strip_outer(s); guards=[]
    for _ in range(50):
        m=re.match(r"(∀|∃)\s*", s)
        if not m: break
        i=m.end(); depth=0
        while i<len(s):
            ch=s[i]
            if ch in "({[": depth+=1
            elif ch in ")}]": depth-=1
            elif ch=="," and depth==0: break
            i+=1
        b=s[m.end():i].strip()
        # binder guard:  x1 ≤ 999999   or x1 < 5
        if "≤" in b or "<" in b:
            guards.append(b)
        s=strip_outer(s[i+1:])
    return guards, s
def split_arrows(s):
    out=[]; depth=0; cur=""; i=0
    while i<len(s):
        ch=s[i]
        if ch in "({[": depth+=1
        elif ch in ")}]": depth-=1
        if depth==0 and s[i:i+1]=="→":
            out.append(cur.strip()); cur=""; i+=1; continue
        cur+=ch; i+=1
    out.append(cur.strip())
    return [x for x in out if x]
def shape(s):
    s=re.sub(r"\b(x|h|n|m|k|p|q|a|b|e|u|v)\d+\b","V",s)
    return re.sub(r"\s+"," ",s).strip()
def parse(stmt):
    guards, body = peel(stmt)
    segs = split_arrows(body)
    hyps = frozenset(shape(x) for x in segs[:-1]) | frozenset(shape(g) for g in guards)
    return hyps, shape(segs[-1])
def theorem_type(p,name):
    txt=p.read_text(encoding="utf-8",errors="replace")
    m=re.search(r"^theorem\s+"+re.escape(name)+r"\b(.*?):=\s*by",txt,re.S|re.M)
    if not m: return None
    s=m.group(1); i=0; depth=0
    while i<len(s):
        ch=s[i]
        if ch in "({[": depth+=1
        elif ch in ")}]": depth-=1
        elif ch==":" and depth==0: return s[i+1:].strip()
        i+=1
pub=[]
for p in ROOT.rglob("Task*.lean"):
    t=theorem_type(p,"Conjectures.Cuts."+p.stem)
    if not t: continue
    pr=parse(t)
    if pr: pub.append((p.stem, pr[0], pr[1], str(p)))
print("published parsed:", len(pub))
avail=json.load(open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\child_stmts3.json",encoding="utf-8"))
hits=[]
for tid,v in avail.items():
    pr=parse(v["statement"])
    if not pr: continue
    ah,ac=pr
    for hexid,ph,pc,f in pub:
        if pc==ac and ph<=ah and hexid!=tid:
            hits.append((tid,v["points"],hexid,len(ph),len(ah),f))
print("hits after guard fix:", len(hits))
for h in hits[:12]: print(h)
json.dump(hits,open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\weaken_hits2.json","w"),indent=1)
