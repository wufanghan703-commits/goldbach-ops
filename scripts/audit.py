#!/usr/bin/env python3
"""One-command audit of the exact rational 17-square certificates.

Steps
-----
1. Re-validate every certificate with exact rational arithmetic (independent of
   the Lean proofs): unit vectors, 136 pairwise separations, containment margins.
2. Optionally replay the generators and require byte-identical Lean output
   (``--replay``).  Requires that the generators are run from the repo root.
3. Optionally typecheck every Lean file with the pinned toolchain
   (``--lake PATH\\to\\lake.exe --lean-dir PATH\\to\\lean-project``).

Usage
-----
    python audit.py
    python audit.py --replay
    python audit.py --replay --lake "C:/.../lake.exe" --lean-dir "C:/.../gb2/lean"

Exit code 0 means every requested check passed.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

CERT_SIDES = [
    ("sp17_cert.json", "46756/10000"),
    ("sp17_cert2.json", "46755301/10000000"),
    ("sp17_cert4.json", "467553009362/100000000000"),
    ("sp17_cert6.json", "4675530093606/1000000000000"),
    ("sp17_cert_ultra.json", "467553009360456/100000000000000"),
]

GENERATORS = [
    ("gen_cert_lean.py", "SquarePacking46756.lean"),
    ("gen_cert_lean2.py", "SquarePackingOpt.lean"),
    ("gen_cert_lean3.py", "SquarePackingSharp.lean"),
    ("gen_cert_lean4.py", "SquarePackingSharp2.lean"),
    ("gen_cert_lean5.py", "SquarePackingUltra.lean"),
]

LEAN_FILES = [
    "SquarePackingEndpoint.lean",
    "SquarePacking46756.lean",
    "SquarePackingOpt.lean",
    "SquarePackingSharp.lean",
    "SquarePackingSharp2.lean",
    "SquarePackingUltra.lean",
    "Monotonicity.lean",
    "SquarePackingBridge.lean",
    "SquarePackingRefutation.lean",
]

failures = []


def fail(msg):
    failures.append(msg)
    print("FAIL: " + msg)


def check_certificates():
    print("== 1. exact certificate re-validation ==")
    for name, side_s in CERT_SIDES:
        path = os.path.join(HERE, name)
        if not os.path.exists(path):
            fail("%s missing" % name)
            continue
        data = json.load(open(path, encoding="utf-8-sig"))
        side = Fraction(side_s)
        if Fraction(data["side"]) != side:
            fail("%s declares side %s, expected %s" % (name, data["side"], side_s))
            continue
        squares = data["squares"]
        pairs = data["pairs"]
        if len(squares) != 17 or len(pairs) != 136:
            fail("%s has %d squares / %d pairs" % (name, len(squares), len(pairs)))
            continue
        min_contain = None
        for q in squares:
            x, y = Fraction(q["x"]), Fraction(q["y"])
            a, b = Fraction(q["a"]), Fraction(q["b"])
            if a * a + b * b != 1:
                fail("%s: non-unit orientation %s %s" % (name, q["a"], q["b"]))
            radius = (abs(a) + abs(b)) / 2
            for margin in (x, side - x, y, side - y):
                v = margin - radius
                min_contain = v if min_contain is None else min(min_contain, v)
        min_pair = None
        for pr in pairs:
            i, j = pr["i"], pr["j"]
            w1, w2 = Fraction(pr["w1"]), Fraction(pr["w2"])
            si, sj = squares[i], squares[j]
            def radius(s):
                a, b = Fraction(s["a"]), Fraction(s["b"])
                return (abs(Fraction(a) * w1 + Fraction(b) * w2)
                        + abs(-Fraction(b) * w1 + Fraction(a) * w2)) / 2
            dcx = Fraction(si["x"]) - Fraction(sj["x"])
            dcy = Fraction(si["y"]) - Fraction(sj["y"])
            gap = abs(w1 * dcx + w2 * dcy) - radius(si) - radius(sj)
            if gap != Fraction(pr["gap"]):
                fail("%s: stored gap for pair (%d,%d) is wrong" % (name, i, j))
            min_pair = gap if min_pair is None else min(min_pair, gap)
        if min_contain <= 0 or min_pair <= 0:
            fail("%s: non-positive margins" % name)
        else:
            print("  %-22s side %-28s containment %9.3e  pair %9.3e  OK"
                  % (name, side_s, float(min_contain), float(min_pair)))


def check_sampling(n):
    """Independent geometric cross-check: sample n interior points per square and
    verify that no point of square i lies strictly inside square j, and that all
    corners stay inside the container.  Different code path from step 1."""
    import random
    print("== 1b. sampled point-membership cross-check (%d samples/square) ==" % n)
    rng = random.Random(0)
    for name, side_s in CERT_SIDES:
        data = json.load(open(os.path.join(HERE, name), encoding="utf-8-sig"))
        side = float(Fraction(side_s))
        sq = [(float(Fraction(q["x"])), float(Fraction(q["y"])),
               float(Fraction(q["a"])), float(Fraction(q["b"]))) for q in data["squares"]]
        worst = 1e9
        for (cx, cy, a, b) in sq:
            for s in (-0.5, 0.5):
                for t in (-0.5, 0.5):
                    px, py = cx + s * a - t * b, cy + s * b + t * a
                    worst = min(worst, px, side - px, py, side - py)
        overlaps = 0
        for i in range(17):
            cxi, cyi, ai, bi = sq[i]
            pts = []
            for _ in range(n):
                st = rng.uniform(-0.5, 0.5)
                tt = rng.uniform(-0.5, 0.5)
                pts.append((cxi + st * ai - tt * bi, cyi + st * bi + tt * ai))
            for j in range(17):
                if i == j:
                    continue
                cxj, cyj, aj, bj = sq[j]
                for (px, py) in pts:
                    dx, dy = px - cxj, py - cyj
                    if (0.5 - max(abs(dx * aj + dy * bj), abs(-dx * bj + dy * aj))) > 0:
                        overlaps += 1
                        break
        ok = overlaps == 0 and worst > 0
        print("  %-22s corner margin %9.3e  overlaps %d  %s"
              % (name, worst, overlaps, "OK" if ok else "FAIL"))
        if not ok:
            fail("%s sampled cross-check" % name)


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def normalised(path):
    return open(path, "rb").read().replace(b"\r\n", b"\n")


def check_replay():
    print("== 2. generator replay (byte equality up to newlines) ==")
    for script, target in GENERATORS:
        tgt = os.path.join(HERE, target)
        if not os.path.exists(tgt):
            fail("%s missing" % target)
            continue
        before = normalised(tgt)
        r = subprocess.run([sys.executable, "-X", "utf8", script], cwd=HERE,
                           capture_output=True, text=True)
        if r.returncode != 0:
            fail("%s exited %d: %s" % (script, r.returncode, (r.stderr or "")[-300:]))
            continue
        ok = normalised(tgt) == before
        print("  %-20s -> %-26s identical=%s" % (script, target, ok))
        if not ok:
            fail("%s does not reproduce %s" % (script, target))


def check_lean(lake, lean_dir):
    print("== 3. Lean typecheck (%s) ==" % lake)
    for f in LEAN_FILES:
        path = os.path.join(HERE, f)
        if not os.path.exists(path):
            fail("%s missing" % f)
            continue
        t0 = time.time()
        r = subprocess.run([lake, "-d", lean_dir, "env", "lean", path],
                           capture_output=True, text=True)
        dt = time.time() - t0
        ok = r.returncode == 0
        print("  %-30s exit=%d %6.1fs  %s" % (f, r.returncode, dt, "OK" if ok else "FAIL"))
        if not ok:
            fail("%s does not compile: %s" % (f, (r.stderr or "")[-400:]))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--replay", action="store_true", help="replay the generators")
    ap.add_argument("--sample", type=int, default=0, metavar="N",
                    help="also sample N interior points per square (geometric cross-check)")
    ap.add_argument("--lake", default=None, help="path to lake.exe (enables typechecking)")
    ap.add_argument("--lean-dir", default=None, help="Lean project directory holding the Mathlib cache")
    args = ap.parse_args()

    check_certificates()
    if args.sample:
        check_sampling(args.sample)
    if args.replay:
        check_replay()
    if args.lake:
        if not args.lean_dir:
            ap.error("--lake requires --lean-dir")
        check_lean(args.lake, args.lean_dir)

    print()
    if failures:
        print("AUDIT FAILED (%d problem(s))" % len(failures))
        return 1
    print("AUDIT PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
