#!/usr/bin/env python3
"""Convert gp output lines "STEPi=[N, t, s, a, [x, y]]" to steps JSON."""
import ast
import json
import sys
from io import open

src, out = sys.argv[1], sys.argv[2]
steps = []
for line in open(src, "r", encoding="utf-8", errors="replace"):
    line = line.strip()
    if not line.startswith("STEP"):
        continue
    payload = line.split("=", 1)[1].strip()
    N, t, s, a, xy = ast.literal_eval(payload)
    steps.append({"N": N, "t": t, "s": s, "a": a, "x": xy[0], "y": xy[1]})
steps.sort(key=lambda r: -r["N"])
json.dump(steps, open(out, "w", encoding="utf-8"), indent=1)
print("steps:", len(steps), "->", out)
