import json, io
d = json.load(open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\gaps_main.json", encoding="utf-8-sig"))
gaps = d["gaps"] if isinstance(d, dict) else d
ids = ["L-goldbach-b13-residual-dyadic-mean-square","L-goldbach-b13-residual-point-concentration",
       "L-goldbach-b13-residual-short-window-concentration","L-goldbach-finite-collar-signed-budget",
       "L-goldbach-finite-paired-wheel-sifted-support","L-goldbach-finite-rough-four-fourteen",
       "L-goldbach-linnik-eleven-all-even-grh","L-goldbach-linnik-eleven-high-range-grh"]
by = {g["id"]: g for g in gaps} if isinstance(gaps, list) else gaps
out = []
for i in ids:
    g = by.get(i)
    if not g:
        out.append(f"{i}: NOT FOUND"); continue
    st = g.get("statement") or ""
    out.append(f"{i}\n  file={g.get('file')}\n  module={g.get('module')}\n  imports={g.get('imports')}\n  len={len(st)} stmt={st[:400]}")
open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\new_tasks.txt","w",encoding="utf-8").write("\n\n".join(out))
print("done", len(out))