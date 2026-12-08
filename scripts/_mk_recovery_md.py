import io, json
from collections import Counter
M = json.load(io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\child_stmts3.json", encoding="utf-8"))
print("entries:", len(M))
print("points:", sorted(v["points"] for v in M.values())[:10], "... max", max(v["points"] for v in M.values()))
print("parents:", len(set(v["file"] for v in M.values())))
print("binder idx:", Counter(v["binder_index"] for v in M.values()))
rows = sorted(M.items(), key=lambda kv: kv[1]["points"])
lines = []
lines.append("# Recovered frozen statements of available Goldbach cut-child tasks\n")
lines.append("Generated 2026-11-30 from public data: `goldbach-proofs` main a4240120 and `tools/goldbach.py tasks`.\n")
lines.append("Convention: child id = sha256(\"goldbach\\n\" + S)[:24], where S is a cut binder's type with one outer paren layer stripped (whitespace-collapsed variants also accepted).\n")
lines.append("| points | task id | parent file | binder | statement |")
lines.append("|---|---|---|---|---|")
for tid, v in rows:
    st = v["statement"].replace("|", "\\|")
    lines.append("| %d | L-goldbach-cut-%s | %s | %d | `%s` |" % (v["points"], tid, v["file"].replace("\\", "/"), v["binder_index"], st))
md = "\n".join(lines) + "\n"
io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\cut_child_recovery.md", "w", encoding="utf-8").write(md)
print("md bytes:", len(md.encode("utf-8")))
