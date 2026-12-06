import ast, json, sys, io

src, out = sys.argv[1], sys.argv[2]
steps = []
for line in io.open(src, encoding="utf-8", errors="replace"):
    line = line.strip().rstrip(";")
    if line.startswith("STEP"):
        line = line.split("=", 1)[1].strip()
    if not (line.startswith("[") and line.endswith("]")):
        continue
    N, t, s, a, xy = ast.literal_eval(line)
    steps.append({"N": N, "t": t, "s": s, "a": a, "x": xy[0], "y": xy[1]})
steps.sort(key=lambda r: -r["N"])
json.dump(steps, io.open(out, "w", encoding="utf-8"), indent=1)
print("steps:", len(steps))
