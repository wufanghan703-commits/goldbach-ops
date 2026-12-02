"""b13: coefficient probe for the nondegenerate range.

For n > 2*edge the count C(n,g,h) equals
    #{t in (edge, n-edge) : t = t0 mod L} = (n - 2*edge)/L + O(1),  L = lcm(g,h),
so the farCount main term becomes

    farCount = (-2*edge) * T(n) + U(n) + O(sum |w*mh|/L)

with   T(n) = sum_{pairs} w * mh / L        (the n^{63/64} coefficient)
       U(n) = sum_{pairs} w * mh            (the O(1) coefficient)
       mh   = -mu(c) * Lambda(b),  w = X-weight.

This script computes T, U and farCount on the same pair set as b13_far_probe.py
for small n, to see whether T and U cancel.
"""
import math
import sys

from b13_far_probe import Ctx, sieve_funs, squarefree_table, low_kept, count_C


def run(n, verbose=False):
    ctx = Ctx(n)
    mu, lam, primes = sieve_funs(n)
    sf = squarefree_table(n, ctx.c768)
    X = []
    for a in range(ctx.U + 1, ctx.B1 + 1):
        wsum = sum(mu[d] for d in range(ctx.U + 1, a + 1) if a % d == 0)
        b_lo = ctx.Lcap // a + 1
        b_hi = n // a
        for b in range(max(1, b_lo), b_hi + 1):
            g = a * b
            if sf[g]:
                from b13_far_probe import fprime
                X.append((g, wsum * fprime(ctx, ctx.PL, b, mu, lam, primes)))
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
    if verbose:
        print(f"n={n}: |X|={len(X)} |longLow|={len(LL)} pairs={len(X)*len(LL)}", flush=True)
    far = 0.0
    T = 0.0
    U = 0.0
    V = 0.0   # sum |w*mh|/L  (size of the O(1) remainder)
    used = 0
    narrow = ctx.narrowProduct
    edge = ctx.edge
    for (b, c, h) in LL:
        mh = -mu[c] * lam[b]
        for (g, w) in X:
            if g * h <= narrow:
                continue
            d = math.gcd(g, h)
            if n % d:
                continue
            if not low_kept(ctx, g, h):
                continue
            if g <= ctx.g217_512:
                continue
            if abs(g - h) <= ctx.n25:
                continue
            L = g * h // d
            C = count_C(ctx, g, h)
            D = C - d * n / (g * h)
            far += w * mh * D
            T += w * mh / L
            U += w * mh
            V += abs(w * mh) / L
            used += 1
    print(
        f"n={n}: far={far:.6e} far/n={far/n:.6e} | T={T:.6e} T*edge={T*edge:.6e} "
        f"(T*edge)/n={(T*edge)/n:.6e} | U={U:.6e} U/n={U/n:.6e} | V={V:.6e} pairs={used}",
        flush=True,
    )
    return far, T, U, V


if __name__ == "__main__":
    ns = [int(x) for x in (sys.argv[1:] or ["10000", "20000", "50000", "100000"])]
    for n in ns:
        run(n, verbose=True)
