"""Statement-integrity audit of the desk's published Task*.lean files.

For every lean/Conjectures/Cuts/Task<hex>.lean (and Task<hex> elsewhere), extract the
declaration whose name ends in Task<hex> (the desk requires the main theorem to be named
Conjectures.Cuts.Task<hex>), take its type text, strip one outer parenthesis layer, and
check sha256(<desk-prefix> + text)[:24] == <hex> for every candidate desk prefix.

Reports per file: ok / mismatch / parse-error, and for mismatches the closest prefix.
"""

import hashlib
import io
import json
import os
import re
import sys

ROOT = r"D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs\lean\Conjectures"
OUT = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\task_statement_audit.json"

PREFIXES = ["goldbach", "square-packing", "twin-primes", "quadratic-primes",
            "log-rank", "no-three-in-line", "joshi-abc", "hash-collision-lab"]


def norm_variants(text):
    t = text.strip()
    vs = [("raw", t)]
    if t.startswith("(") and t.endswith(")"):
        vs.append(("strip1", t[1:-1].strip()))
    vs.append(("ws", re.sub(r"\s+", " ", t)))
    if len(vs) > 1:
        vs.append(("ws_strip1", re.sub(r"\s+", " ", vs[1][1])))
    return vs


def extract_type(s, hexid):
    """Return the type text of the declaration named ...Task<hexid>, or None."""
    # find the last declaration line ending with Task<hexid>
    pat = re.compile(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:theorem|lemma|def)\s+([A-Za-z0-9_.']*Task" + hexid + r")\b")
    ms = list(pat.finditer(s))
    if not ms:
        return None
    m = ms[-1]
    tail = s[m.start():]
    # skip the declaration name
    rest = tail[m.end() - m.start():]
    # binders come before the top-level ':'
    depth = 0
    j = None
    for idx, ch in enumerate(rest):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0:
            # skip ':=' occurrences
            if rest[idx:idx + 2] == ":=":
                continue
            j = idx
            break
    if j is None:
        return None
    body = rest[j + 1:]
    # find the proof terminator ':=' at depth 0
    depth = 0
    k = None
    for idx in range(len(body) - 1):
        ch = body[idx]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0 and body[idx:idx + 2] == ":=":
            k = idx
            break
    if k is None:
        return None
    tp = body[:k].strip()
    # if there were binders, the type is (b1) -> (b2) -> ... which we cannot
    # reconstruct textually; only handle binder-free declarations exactly
    prefix = rest[:j].strip()
    return tp, prefix


def main():
    files = []
    for dirpath, _dirnames, filenames in os.walk(ROOT):
        if ".lake" in dirpath:
            continue
        for fn in filenames:
            if fn.endswith(".lean") and re.match(r"Task[0-9a-f]{24}\.lean$", fn):
                files.append(os.path.join(dirpath, fn))
    files.sort()
    print("task files:", len(files))
    res = {"files": len(files), "ok": 0, "mismatch": [], "no_decl": [], "binders": 0}
    for fp in files:
        hexid = os.path.basename(fp)[4:-5]
        try:
            s = io.open(fp, encoding="utf-8").read()
        except UnicodeDecodeError:
            s = io.open(fp, encoding="utf-8-sig", errors="replace").read()
        got = extract_type(s, hexid)
        if got is None:
            res["no_decl"].append(fp)
            continue
        tp, binder_prefix = got
        if binder_prefix.strip():
            res["binders"] += 1
        matched = None
        for pref in PREFIXES:
            for name, v in norm_variants(tp):
                h = hashlib.sha256((pref + "\n" + v).encode("utf-8")).hexdigest()[:24]
                if h == hexid:
                    matched = (pref, name)
                    break
            if matched:
                break
        if matched:
            res["ok"] += 1
        else:
            res["mismatch"].append({"file": fp, "binder_prefix": binder_prefix[:80],
                                    "type_head": tp[:120]})
    print("ok:", res["ok"], "mismatch:", len(res["mismatch"]), "no_decl:", len(res["no_decl"]),
          "with_binders:", res["binders"])
    io.open(OUT, "w", encoding="utf-8", newline="\n").write(json.dumps(res, indent=1))
    print("wrote", OUT)


if __name__ == "__main__":
    main()
