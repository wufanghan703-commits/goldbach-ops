"""Exact farCount + insideHigh probe for b13 (real arithmetic, no integrals).

insideHigh n = sum_{i in X n, u_i <= expandedCap} sum_{j in longHigh n, vh_j <= expandedCap}
   [originalInside(u_i, vh_j) and keepHigh(u_i, vh_j) and squareFree u_i and squareFree vh_j]
   * w(n,i) * (-mu(j.1)) * FPrime(PR n, j.2.2) * symmetric(n, u_i, vh_j, K n / j.2.2)
where symmetric is integer-ramp valued (real).  farCount is imported from b13_far_probe.
"""
import math, sys
sys.path.insert(0, r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ops-repo\tools")
import b13_far_probe as F

def egcd(a, b):
    if b == 0:
        return (1, 0, a)
    x, y, d = egcd(b, a % b)
    return (y, x - (a // b) * y, d)

def ramp(m, r):
    if m <= 1:
        return 0.0
    rem = r % m  # r is int; Lean Int.emod with positive m is nonneg
    return (m - 1) / (2.0 * m) - rem / float(m)

def sym(ctx, u, v, p):
    n = ctx.n
    d0 = math.gcd(u, v)
    if n % d0: return 0.0
    if not (v * p < n): return 0.0
    g, h = u // d0, v // d0
    z = n // d0
    ag, _, _ = egcd(g, h)
    ah, _, _ = egcd(h, g)
    return ramp(h, z * ag - 1) + ramp(g, z * ah - p - 1)

def keep_high(ctx, u, v):
    n = ctx.n
    moved = (v <= ctx.modLow) and (u * v <= ctx.widerProduct)
    def between(lo, hi):
        return (u <= ctx.extended) and (lo < v <= hi) and (u * v <= ctx.widerProduct)
    bt = math.gcd(v, n) <= ctx.c2048
    return (not moved) and bt and (not between(ctx.modLow, ctx.modMid)) and (not between(ctx.modMid, ctx.modWider))

def inside_kept(ctx, u, v, sf, mu):
    if not F.original_inside(ctx, u, v):
        return False
    if not keep_high(ctx, u, v):
        return False
    if not sf[u] or not sf[v]:
        return False
    return True

def run(n):
    ctx = F.Ctx(n)
    # extra params for high side
    ctx.B2 = F.floor_pow(n, 1, 3)
    ctx.split = F.floor_pow(n, 7, 12)
    ctx.PR = max(1, F.floor_pow(n, 1, 256))
    mu, lam, primes = F.sieve_funs(n)
    sf = F.squarefree_table(n, ctx.c768)
    narrow = ctx.narrowProduct
    # X with w
    X = []
    for a in range(ctx.U + 1, ctx.B1 + 1):
        wsum = sum(mu[d] for d in range(ctx.U + 1, a + 1) if a % d == 0)
        for b in range(max(1, ctx.Lcap // a + 1), n // a + 1):
            g = a * b
            if sf[g]:
                X.append((g, wsum * F.fprime(ctx, ctx.PL, b, mu, lam, primes)))
    # longLow
    LL = []
    for b in primes:
        if b <= ctx.U or b > min(n, ctx.K) or n % b == 0: continue
        for c in range(1, min(ctx.U, n // b) + 1):
            if b * c > ctx.stepCap:
                LL.append((b, c, b * c))
    far = 0.0; far_used = 0
    for (b, c, h) in LL:
        mh = -mu[c] * lam[b]
        for (g, w) in X:
            gh = g * h
            if gh <= narrow: continue
            d = math.gcd(g, h)
            if n % d: continue
            if not F.low_kept(ctx, g, h): continue
            if g <= ctx.g217_512 or abs(g - h) <= ctx.n25: continue
            far += w * mh * (F.count_C(ctx, g, h) - d * n / gh)
            far_used += 1
    # longHigh from Z
    LH = []
    k1 = ctx.K + 1
    for dd in range(1, ctx.U + 1):
        e_lo = ctx.B2 // dd + 1
        e_hi = min(ctx.split // dd, (n // k1) // dd)
        for e in range(e_lo, e_hi + 1):
            for f in range(1, n + 1):
                vh = dd * e * f
                if vh > n: break
                if vh > ctx.stepCap and vh <= ctx.expandedCap:
                    LH.append((dd, f, vh))
    # group X by g for range queries
    import bisect
    Xg = {}
    for (g, w) in X:
        if g <= ctx.expandedCap:
            Xg.setdefault(g, []).append(w)
    keys = sorted(Xg)
    g_floor = max(ctx.stepCap * ctx.stepCap, ctx.productCap, ctx.b8191)
    ins = 0.0; ins_used = 0
    for (dd, f, vh) in LH:
        mf = -mu[dd] * F.fprime(ctx, ctx.PR, f, mu, lam, primes)
        lo = g_floor // vh + 1
        lo = max(lo, ctx.g27_64 + 1)
        hi = ctx.expandedCap
        i0 = bisect.bisect_right(keys, lo - 1)
        i1 = bisect.bisect_right(keys, hi)
        for k in range(i0, i1):
            g = keys[k]
            if not inside_kept(ctx, g, vh, sf, mu): continue
            p = ctx.K // f
            sv = sym(ctx, g, vh, p)
            if sv == 0.0: continue
            for w in Xg[g]:
                ins += w * mf * sv
                ins_used += 1
    print(f"n={n}: |X|={len(X)} |longLow|={len(LL)} |longHigh|={len(LH)}")
    print(f"n={n}: farCount={far:.6e} ratio={far/n:.4e} pairs={far_used}")
    print(f"n={n}: insideHigh={ins:.6e} ratio={ins/n:.4e} pairs={ins_used}")
    print(f"n={n}: far+inside={(far+ins):.6e} ratio={(far+ins)/n:.4e}")

if __name__ == "__main__":
    for n in [int(x) for x in (sys.argv[1:] or ["100000"])]:
        run(n)
