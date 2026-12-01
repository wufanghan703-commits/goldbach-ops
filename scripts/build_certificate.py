"""Exact rational 17-square packing certificate with tunable precision.

Usage: python sp17_rat3.py DELTA_NUM DELTA_DEN SIDE_NUM SIDE_DEN OUT.json

Environment:
  CERT_DEN      denominator used to round the centres (default 10^12)
  CERT_ANG_DEN  denominator used to rationalise tan(theta/2) (default CERT_DEN)
"""
import json
import math
import os
import sys
from fractions import Fraction as F

from sp17_model import BID, S_BID

N = 17
DELTA = F(int(sys.argv[1]), int(sys.argv[2]))
DEN = int(os.environ.get("CERT_DEN", "1000000000000"))
AEN = int(os.environ.get("CERT_ANG_DEN", str(DEN)))
S = F(int(sys.argv[3]), int(sys.argv[4]))
OUT = sys.argv[5]


def q(x):
    return F(round(x * DEN), DEN)


def rot_table():
    out = []
    for _, _, deg in BID:
        th = math.radians(deg)
        t = F(math.tan(th / 2)).limit_denominator(AEN)
        den = 1 + t * t
        out.append(((1 - t * t) / den, 2 * t / den, t))
    return out


def main():
    rots = rot_table()
    centres = [(q(p[0] * (1 + DELTA)), q(p[1] * (1 + DELTA))) for p in BID]

    min_contain = None
    for i in range(N):
        a, b, _ = rots[i]
        x, y = centres[i]
        assert a * a + b * b == 1, i
        r = (abs(a) + abs(b)) / 2
        for m in (r - x, x + r - S, r - y, y + r - S):
            margin = -m
            if min_contain is None or margin < min_contain:
                min_contain = margin
    print("side:", float(S), "delta:", float(DELTA), "den:", DEN, "ang_den:", AEN)
    print("min containment margin:", float(min_contain))

    pairs = []
    min_gap = None
    worst = None
    for i in range(N):
        for j in range(i + 1, N):
            best = None
            cands = []
            for src in (i, j):
                a, b, _ = rots[src]
                cands += [(a, b), (-a, -b), (-b, a), (b, -a)]
            for (w1, w2) in cands:
                dx = centres[j][0] - centres[i][0]
                dy = centres[j][1] - centres[i][1]
                L = w1 * dx + w2 * dy
                rho = []
                for m in (i, j):
                    am, bm, _ = rots[m]
                    rho.append((abs(am * w1 + bm * w2) + abs(-bm * w1 + am * w2)) / 2)
                need = rho[0] + rho[1]
                for sgn in (1, -1):
                    val = sgn * L
                    gap = val - need
                    if best is None or gap > best[0]:
                        best = (gap, (sgn * w1, sgn * w2), rho[0], rho[1], val)
            gap, w, r1, r2, val = best
            pairs.append({
                "i": i, "j": j, "w1": str(w[0]), "w2": str(w[1]),
                "rho_i": str(r1), "rho_j": str(r2), "gap": str(gap),
            })
            if min_gap is None or gap < min_gap:
                min_gap = gap
                worst = (i, j)
    print("min pair gap:", float(min_gap), "at", worst)

    data = {
        "side": str(S),
        "delta": str(DELTA),
        "den": DEN,
        "squares": [
            {"x": str(centres[i][0]), "y": str(centres[i][1]),
             "a": str(rots[i][0]), "b": str(rots[i][1])}
            for i in range(N)
        ],
        "pairs": pairs,
        "min_contain_margin": str(min_contain),
        "min_pair_gap": str(min_gap),
    }
    if min_contain <= 0 or min_gap <= 0:
        print("INFEASIBLE: not writing", OUT)
        return 1
    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(data, fh, indent=1)
    print("wrote", OUT)
    return 0


if __name__ == "__main__":
    sys.exit(main())
