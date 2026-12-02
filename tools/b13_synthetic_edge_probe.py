"""b13: synthetic nondegenerate test.

In the real task `edge = n^(63/64)` is always > n/2, so `C` is identically 0 and
the farCount is in the trivial regime.  To test the nondegenerate formula

    C(n,g,h) - M = (-2*edge - 1)/L + O(1/L),   M = d*n/(g*h),  L = g*h/d,

we shrink `edge` artificially (edge = n/8) so that the interval
(edge, n-edge) is nonempty, and check

    farCount_synthetic  ~=  -(2*edge+1) * T,   T = sum w*mh/L.
"""
import math
import sys

import b13_far_probe as bp


class CtxSmall(bp.Ctx):
    def __init__(self, n, edge):
        super().__init__(n)
        self.edge = edge


def run(n, edge_frac=8):
    ctx = CtxSmall(n, n // edge_frac)
    mu, lam, primes = bp.sieve_funs(n)
    sf = bp.squarefree_table(n, ctx.c768)
    X = []
    for a in range(ctx.U + 1, ctx.B1 + 1):
        wsum = sum(mu[d] for d in range(ctx.U + 1, a + 1) if a % d == 0)
        b_lo = ctx.Lcap // a + 1
        b_hi = n // a
        for b in range(max(1, b_lo), b_hi + 1):
            g = a * b
            if sf[g]:
                X.append((g, wsum * bp.fprime(ctx, ctx.PL, b, mu, lam, primes)))
    LL = []
    for b in primes:
        if b <= ctx.U or b > min(n, ctx.K):
            continue
        if n % b == 0:
            continue
        cmax = min(ctx.U, n // b)
        for c in range(1, cmax + 1):
            if b * c > ctx.stepCap:
                LL.append((b, c, b * c))
    far = 0.0
    T = 0.0
    V = 0.0
    used = 0
    for (b, c, h) in LL:
        mh = -mu[c] * lam[b]
        for (g, w) in X:
            if g * h <= ctx.narrowProduct:
                continue
            d = math.gcd(g, h)
            if n % d:
                continue
            if not bp.low_kept(ctx, g, h):
                continue
            if g <= ctx.g217_512:
                continue
            if abs(g - h) <= ctx.n25:
                continue
            L = g * h // d
            C = bp.count_C(ctx, g, h)
            far += w * mh * (C - d * n / (g * h))
            T += w * mh / L
            V += abs(w * mh) / L
            used += 1
    pred = -(2 * ctx.edge + 1) * T
    print(
        f"n={n} edge={ctx.edge} pairs={used}: far={far:.6e}  pred={pred:.6e}  "
        f"ratio={far/pred if pred else float('nan'):.4f}  |far-pred|/n={abs(far-pred)/n:.3e}  "
        f"2edge*|T|/n={2*ctx.edge*abs(T)/n:.3e}  V={V:.3e}",
        flush=True,
    )


if __name__ == "__main__":
    ns = [int(x) for x in (sys.argv[1:] or ["10000", "50000", "100000"])]
    for n in ns:
        run(n)
