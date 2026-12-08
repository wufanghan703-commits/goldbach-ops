"""Single-shot desk watch: one `tasks --limit 2500` query, diff against the last
snapshot, print a compact summary.  Never claims, never polls.

Usage:
    python desk_watch.py                # query the desk once, save snapshot, diff
    python desk_watch.py --from-file F  # parse an existing dump instead of querying
"""
import argparse
import glob
import io
import json
import os
import subprocess
import sys
import time

ENV_DIR = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env"
WATCH_DIR = os.path.join(ENV_DIR, "watch")
REPO = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs"
PY = sys.executable


def load(path):
    raw = io.open(path, "rb").read()
    if raw.startswith(b"\xff\xfe"):
        txt = raw.decode("utf-16")
    else:
        txt = raw.decode("utf-8-sig")
    return json.loads(txt)


def snapshot(tasks, path):
    data = {
        "taken": time.strftime("%Y-%m-%dT%H:%M:%S"),
        "available": len(tasks),
        "min_points": min((t.get("points", 0) for t in tasks), default=0),
        "tasks": {t["id"]: {"points": t.get("points", 0),
                            "claims": t.get("active_claims", 0),
                            "pending": t.get("pending_verifications", 0)}
                  for t in tasks},
    }
    io.open(path, "w", encoding="utf-8", newline="\n").write(json.dumps(data, indent=1))
    return data


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--from-file", default=None)
    ap.add_argument("--problem", default="goldbach")
    args = ap.parse_args()

    os.makedirs(WATCH_DIR, exist_ok=True)
    prev_files = sorted(glob.glob(os.path.join(WATCH_DIR, "snap_*.json")))
    prev = json.loads(io.open(prev_files[-1], encoding="utf-8").read()) if prev_files else None

    if args.from_file:
        dump = args.from_file
    else:
        dump = os.path.join(WATCH_DIR, time.strftime("tasks_%Y%m%d_%H%M.out"))
        cmd = [PY, "-X", "utf8", "tools/goldbach.py", "tasks", "--problem", args.problem,
               "--limit", "2500"]
        env = dict(os.environ)
        env["PYTHONIOENCODING"] = "utf-8"
        r = subprocess.run(cmd, cwd=REPO, capture_output=True, env=env)
        io.open(dump, "wb").write(r.stdout)
        print("query exit=%d bytes=%d -> %s" % (r.returncode, len(r.stdout), dump))
        if r.returncode != 0:
            print((r.stderr or b"").decode("utf-8", "replace")[-800:])
            return 1

    data = load(dump)
    tasks = data.get("tasks", [])
    snap_path = os.path.join(WATCH_DIR, time.strftime("snap_%Y%m%d_%H%M.json"))
    snap = snapshot(tasks, snap_path)

    print("== desk %s @ %s ==" % (args.problem, snap["taken"]))
    print("available=%d  min_points=%d  saved=%s" % (snap["available"], snap["min_points"],
                                                     os.path.basename(snap_path)))
    if prev:
        old = prev["tasks"]
        new = snap["tasks"]
        added = sorted(set(new) - set(old))
        gone = sorted(set(old) - set(new))
        claimed = [i for i in new if i in old and new[i]["claims"] > old[i]["claims"]]
        print("since %s: +%d new, -%d gone, %d newly claimed, min_points %d -> %d"
              % (prev["taken"], len(added), len(gone), len(claimed),
                 prev["min_points"], snap["min_points"]))
        for i in added[:8]:
            print("   NEW  %5d %s" % (new[i]["points"], i))
        for i in gone[:8]:
            print("   GONE %5d %s" % (old[i]["points"], i))
        for i in claimed[:8]:
            print("   CLAIMED %5d %s (%d -> %d)" % (new[i]["points"], i,
                                                   old[i]["claims"], new[i]["claims"]))
    cheapest = sorted(tasks, key=lambda t: t.get("points", 0))[:8]
    print("cheapest now:")
    for t in cheapest:
        zh = (t.get("plain_statement") or {}).get("zh", "") or ""
        print("   %5d %-52s %s" % (t.get("points", 0), t["id"], zh[:60].replace("\n", " ")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
