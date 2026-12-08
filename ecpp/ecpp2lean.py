#!/usr/bin/env python3
"""One-click: N -> Lean ECPP certificate.

Usage:
  python ecpp2lean.py <N-expression> <out.lean> [--module Name] [--term Terminal]

N-expression is a gp expression (e.g. "10^316-55301" or "100000000000000000039").
Requires PARI gp at ecpp/pari/gp.exe and the anchor bank module.
"""
import ast
import io
import json
import os
import subprocess
import sys
import tempfile

GP = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\pari\gp.exe"


def run_gp(expr, stack="2000M"):
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False, encoding="ascii") as f:
        out = f.name
    script = (
        'v=primecert(%s);\n' % expr
        + 'for(i=1,#v, write("%s", v[i]));\n' % out.replace("\\", "/")
    )
    with tempfile.NamedTemporaryFile("w", suffix=".gp", delete=False, encoding="ascii") as f:
        f.write(script)
        gpfile = f.name
    env = dict(os.environ)
    subprocess.run([GP, "-q", "-s", stack, "-f", gpfile], check=True, capture_output=True, env=env)
    steps = []
    for line in io.open(out, encoding="utf-8", errors="replace"):
        line = line.strip().rstrip(";")
        if not (line.startswith("[") and line.endswith("]")):
            continue
        N, t, s, a, xy = ast.literal_eval(line)
        steps.append({"N": N, "t": t, "s": s, "a": a, "x": xy[0], "y": xy[1]})
    steps.sort(key=lambda r: -r["N"])
    assert steps, "no steps parsed"
    return steps


def rows_of(steps):
    rows = []
    for st in steps:
        N, t, s, a, x, y = st["N"], st["t"], st["s"], st["a"], st["x"], st["y"]
        a4 = a % N
        a6 = (y * y - x * x * x - a * x) % N
        d = (4 * a4 ** 3 + 27 * a6 ** 2) % N
        di = pow(d, -1, N)

        def add(P, Q):
            if P is None:
                return Q
            if Q is None:
                return P
            (px, py), (qx, qy) = P, Q
            if px == qx and (py + qy) % N == 0:
                return None
            if px == qx and py == qy:
                lam = (3 * px * px + a4) * pow(2 * py, -1, N) % N
            else:
                lam = (qy - py) * pow((qx - px) % N, -1, N) % N
            rx = (lam * lam - px - qx) % N
            ry = (lam * (px - rx) - py) % N
            return (rx, ry)

        R, B, k = None, (x % N, y % N), s
        while k:
            if k & 1:
                R = add(R, B)
            B = add(B, B)
            k >>= 1
        rows.append((N, a4, a6, R[0], R[1], di))
    return rows


def factor(n):
    fs, d = [], 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            fs.append((d, e))
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append((n, 1))
    return fs


def witness(p, facs):
    for w in range(2, 1000):
        if pow(w, p - 1, p) != 1:
            continue
        if all(pow(w, (p - 1) // q, p) != 1 for q, _ in facs):
            return w
    raise SystemExit("no witness for %d" % p)


def emit(steps, out, module):
    rows = rows_of(steps)
    N0, t0, s0 = steps[-1]["N"], steps[-1]["t"], steps[-1]["s"]
    terminal = (N0 + 1 - t0) // s0
    certs, todo, order = {}, [terminal], []
    while todo:
        p = todo.pop()
        if p in certs:
            continue
        fs = factor(p - 1)
        certs[p] = (witness(p, fs), fs)
        order.append(p)
        for q, _ in fs:
            if q not in certs:
                todo.append(q)
    order = order[::-1]
    L = ["import Conjectures.Goldbach.Rfc11Top316AnchorBank", "", "open Rfc11Top316Batch", "",
         "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
         "theorem terminal_prime : Nat.Prime %d := by" % terminal,
         "  primality (cert := .witnesses ["]
    entries = ["    .lucas { root := %d, primeFactors := [%s] }"
               % (certs[p][0], ", ".join(str(q) for q, _ in certs[p][1])) for p in order]
    L.append(",\n".join(entries) + "])")
    L += ["", "def rows : List Row := ["]
    for i, r in enumerate(rows):
        L.append("  \u27e8%d, %d, %d, %d, %d, %d\u27e9%s" % (r + ("," if i + 1 < len(rows) else "]",)))
    L += ["", "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
          "theorem prime_of_cert : Nat.Prime %d :=" % steps[0]["N"],
          "  prime_of_checked_rows (terminal := %d) (rows := rows) terminal_prime (by decide)" % terminal]
    open(out, "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")
    return len(rows), terminal


if __name__ == "__main__":
    expr, out = sys.argv[1], sys.argv[2]
    steps = run_gp(expr)
    n, term = emit(steps, out, "")
    print("steps", len(steps), "rows", n, "terminal", term, "->", out)
