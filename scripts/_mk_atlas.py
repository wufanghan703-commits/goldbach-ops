import io, json
prem = json.load(io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\child_stmts3.json", encoding="utf-8"))
par  = json.load(io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\concl_hits.json", encoding="utf-8"))
L = []
L.append("# Goldbach desk: available cut tasks mapped to published cut files\n")
L.append("Generated 2026-11-30 from public data only: the public repository `goldbach-proofs` at main `a42401204bb8e21b33f806cdbe0e0735f8b3aba8` and the public task list printed by `tools/goldbach.py tasks --limit 2500` (2142 available tasks at the time). No task-detail API was used.\n")
L.append("## Convention used\n")
L.append("A cut-child task id is `sha256(\"goldbach\\n\" + S)[:24]` where S is the *type of one binder* of a published `Cut<hex>.lean` theorem, with one outer paren layer stripped (whitespace-collapsed variants also accepted). A cut-parent task id is the same hash applied to the cut theorem's *conclusion*.\n")
L.append("## Result\n")
L.append("- available cut tasks: 2040 (of 2142 total)\n- mapped as a **premise** (binder type) of a published cut: **%d**\n- mapped as the **conclusion** (parent) of a published cut: **%d**\n- unmapped: %d (their registering cut was never published, so the frozen text is not recoverable from public files)\n" % (len(prem), len(par), 2040-len(prem)-len(par)))
L.append("No recovered premise is a bound contradiction (0 of %d), and no available task is proved unconditionally anywhere in main: of 2371 conditional cut theorems, none has all of its premises discharged by a published `Task*.lean` proof, and no `Task*.lean` conclusion matches an available task. So the available pool consists of genuinely unproven analytic obligations.\n" % len(prem))
L.append("## Available tasks that are premises of published cuts (%d)\n" % len(prem))
L.append("| points | task id | parent file | binder | statement |")
L.append("|---|---|---|---|---|")
for tid, v in sorted(prem.items(), key=lambda kv: kv[1]["points"]):
    st = v["statement"].replace("|", "\\|").replace("\n", " ")
    L.append("| %d | L-goldbach-cut-%s | %s | %d | `%s` |" % (v["points"], tid, v["file"].replace("\\","/"), v["binder_index"], st))
L.append("\n## Available tasks that are conclusions of published cuts (%d)\n" % len(par))
L.append("These are registered parent tasks whose cut is published in conditional form (`premises -> conclusion`); the conditional proof does not discharge the task by itself, but it gives the exact premise list needed for any future assembly.\n")
L.append("| points | task id | cut file | theorem |")
L.append("|---|---|---|---|")
for tid, v in sorted(par.items(), key=lambda kv: kv[1]["points"]):
    L.append("| %d | L-goldbach-cut-%s | %s | %s |" % (v["points"], tid, v["file"].replace("\\","/"), v["theorem"]))
md = "\n".join(L) + "\n"
io.open(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\cut_task_atlas.md", "w", encoding="utf-8").write(md)
print("bytes:", len(md.encode("utf-8")), "rows:", len(prem)+len(par))
