"""Fast triage: given a fresh tasks snapshot, flag claimable tasks that look mechanically provable."""
import json,sys,re,os
WATCH=r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\watch"
GAPS=r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\gaps_main.json"
VI=r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\verified_imports.json"

def load_snapshot(p):
    b=open(p,"rb").read(2); enc="utf-16" if b==b"\xff\xfe" else "utf-8"
    raw=open(p,encoding=enc).read(); d=json.loads(raw[raw.find("{"):])
    t=d["tasks"]; items=t if isinstance(t,list) else list(t.values())
    return {x["id"]:x for x in items}

def main(snap):
    pool=load_snapshot(snap)
    gaps={}
    if os.path.exists(GAPS):
        g=json.load(open(GAPS,encoding="utf-8"))
        gaps={x["id"]:x for x in g["gaps"]}
    vi=set()
    if os.path.exists(VI):
        vi=set(json.load(open(VI,encoding="utf-8")))
    rows=[]
    for i,t in pool.items():
        if t["active_claims"]!=0: continue
        g=gaps.get(i)
        st=g["statement"] if g else ""
        imports=g.get("imports") or [] if g else []
        deps=g.get("depends_on") or [] if g else []
        provable_flags=[]
        if st:
            if len(st)<=200: provable_flags.append("short-stmt")
            if "Real.exp" in st and st.count("let")<=4: provable_flags.append("bounded-exp")
            if "Finset.range" in st and "Prime" in st and len(st)<400: provable_flags.append("finite-count")
            if imports and all(m in vi for m in imports): provable_flags.append("imports-verified")
            if not deps: provable_flags.append("no-deps")
            if "RiemannHypothesis" in st or "LFunction" in st: provable_flags.append("GRH-conditional")
        if g and provable_flags:
            rows.append((t["points"],i,g.get("role"),len(st),",".join(provable_flags),imports,st[:160].replace("\n"," ")))
    rows.sort()
    print(f"snapshot {os.path.basename(snap)}: pool {len(pool)}, zero-claim candidates {len(rows)}")
    for r in rows[:25]:
        print(f"  {r[0]:>5} {r[1]} role={r[2]} len={r[3]} flags=[{r[4]}] imports={r[5]}")
        print("        ",r[6])
if __name__=="__main__":
    snaps=sorted([os.path.join(WATCH,f) for f in os.listdir(WATCH) if f.startswith("tasks_") and f.endswith(".out")],
                 key=os.path.getmtime)
    main(sys.argv[1] if len(sys.argv)>1 else snaps[-1])