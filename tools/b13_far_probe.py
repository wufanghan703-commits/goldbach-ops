"""Exact b13 farCount probe (pure integer/real arithmetic).

farCount n = sum_{i in X n} sum_{j in longLow n} [lowKept(u_i, vl_j) and gcd(u_i,vl_j)|n
            and u_i*vl_j > narrowProduct n]
            * w(n,i) * (-mu(vl_j as j.2? c)) * Lambda(j.1)
            * (0 if diagonal else (0 if g <= n^(217/512) else C(n,g,h) - gcd(g,h)*n/(g*h)))

All quantities are real (the complex phases cancel because w, mu, Lambda are real).
"""
import math
from functools import lru_cache

def iroot(n, k):
    x = int(round(n ** (1.0 / k)))
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x

def floor_pow(n, num, den):
    # floor(n ** (num/den)) for n>0
    if num == den:
        return n
    return int(math.floor(n ** (num / den) + 1e-12)) if n < 10**12 else int(math.floor(n ** (num / den)))

def sieve_funs(m):
    mu = [0] * (m + 1); mu[1] = 1
    primes = []
    lam = [0.0] * (m + 1)
    spf = list(range(m + 1))
    is_comp = [False] * (m + 1)
    for i in range(2, m + 1):
        if not is_comp[i]:
            primes.append(i); mu[i] = -1
            for j in range(i * i, m + 1, i):
                is_comp[j] = True
        else:
            continue
    # simpler mobius
    mu = [1] * (m + 1)
    sqfree = [True] * (m + 1)
    for p in primes:
        for j in range(p, m + 1, p):
            mu[j] = -mu[j]
        pp = p * p
        for j in range(pp, m + 1, pp):
            mu[j] = 0
    # Lambda via smallest prime factor
    spf = list(range(m + 1))
    i = 2
    while i * i <= m:
        if spf[i] == i:
            for j in range(i * i, m + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    for m_ in range(2, m + 1):
        p = spf[m_]
        x = m_ // p
        lam[m_] = math.log(p) if x % p != 0 else lam[x]
    return mu, lam, set(primes)

class Ctx:
    def __init__(self, n):
        self.n = n
        self.U = iroot(n, 16); self.B1 = iroot(n, 4); self.K = floor_pow(n, 33, 64)
        self.Lcap = floor_pow(n, 3, 10)
        self.stepCap = self.U * floor_pow(n, 111, 256)
        self.productCap = 2 * floor_pow(n, 4097, 4096)
        self.expandedCap = floor_pow(n, 511, 768)
        self.extended = floor_pow(n, 21, 32)
        self.modLow = floor_pow(n, 515, 1024); self.modMid = floor_pow(n, 133, 256); self.modWider = floor_pow(n, 535, 1024)
        self.widerProduct = 2 * floor_pow(n, 513, 512)
        self.narrowProduct = 2 * floor_pow(n, 1003, 1000)
        self.edge = floor_pow(n, 63, 64)
        self.b8191 = floor_pow(n, 8191, 8192)
        self.c2048 = floor_pow(n, 1, 2048); self.c4096 = floor_pow(n, 1, 4096); self.c128 = floor_pow(n, 1, 128)
        self.g27_64 = floor_pow(n, 27, 64); self.g217_512 = floor_pow(n, 217, 512)
        self.n25 = floor_pow(n, 2, 5); self.c768 = floor_pow(n, 1, 768)
        self.PL = max(1, floor_pow(n, 1, 96))
        self.primes = None

def squarefree(n, m, c768):
    if m == 0: return False
    h = max(2, c768 + 1)
    while h * h <= m:
        if m % (h * h) == 0:
            return False
        h += 1
    return True

def original_inside(ctx, u, v):
    n = ctx.n
    if not (ctx.stepCap ** 2 < u * v): return False
    d = math.gcd(u, v)
    if not (d <= ctx.stepCap): return False
    if not (ctx.productCap < u * v): return False
    if not (ctx.b8191 < u * v): return False
    if not (d <= ctx.c4096): return False
    if not (math.gcd(v, n) <= ctx.c128): return False
    if not (math.gcd(u, n) <= ctx.c2048): return False
    return True

def keep_low(ctx, u, v):
    n = ctx.n
    moved = (v <= ctx.modLow) and (u * v <= ctx.widerProduct)
    def between(lo, hi):
        return (u <= ctx.extended) and (lo < v <= hi) and (u * v <= ctx.widerProduct)
    if moved: return False
    if between(ctx.modLow, ctx.modMid): return False
    if between(ctx.modMid, ctx.modWider): return False
    return math.gcd(v, n) <= ctx.c2048

def low_kept(ctx, g, h):
    if g > ctx.expandedCap: return False
    if not (ctx.g27_64 < g): return False
    if not original_inside(ctx, g, h): return False
    if not keep_low(ctx, g, h): return False
    if not squarefree(ctx.n, g, ctx.c768): return False
    return True

def count_C(ctx, g, h):
    n = ctx.n
    d = math.gcd(g, h)
    if n % d: return 0
    m = g // d * h  # = g*h/d
    # t = g*s, g*s = n mod h  -> (g/d) s = n/d mod (h/d)
    hd = h // d
    gd = (g // d) % hd
    if hd == 1:
        s0 = 0
    else:
        inv = pow(gd % hd, -1, hd) if gd % hd else 0
        s0 = ((n // d) % hd) * inv % hd
    t0 = (g * s0) % m
    lo = ctx.edge + 1
    hi = n - ctx.edge - 1
    if hi < lo: return 0
    def f(x):
        if x < t0: return 0
        return (x - t0) // m + 1
    return f(hi) - f(lo - 1)

def fprime(ctx, P, m, mu, lam, primes):
    if m <= 0: return 0.0
    tot = 0.0
    a = 1
    while a * a <= m:
        if m % a == 0:
            for aa in ({a, m // a}):
                bb = m // aa
                if bb > P and bb in primes:
                    tot += (mu[aa] - (mu[aa] if aa <= P else 0)) * lam[bb]
        a += 1
    return tot

def squarefree_table(n, c768):
    sf = bytearray([1]) * (n + 1)
    h = max(2, c768 + 1)
    while h * h <= n:
        hh = h * h
        for m in range(hh, n + 1, hh):
            sf[m] = 0
        h += 1
    return sf

def run(n, verbose=False):
    ctx = Ctx(n)
    mu, lam, primes = sieve_funs(n)
    sf = squarefree_table(n, ctx.c768)
    # X
    X = []
    for a in range(ctx.U + 1, ctx.B1 + 1):
        wsum = sum(mu[d] for d in range(ctx.U + 1, a + 1) if a % d == 0)
        b_lo = ctx.Lcap // a + 1
        b_hi = n // a
        for b in range(max(1, b_lo), b_hi + 1):
            g = a * b
            if sf[g]:
                X.append((g, wsum * fprime(ctx, ctx.PL, b, mu, lam, primes)))
    # longLow
    LL = []
    for b in primes:
        if b <= ctx.U or b > min(n, ctx.K): continue
        if n % b == 0: continue
        cmax = min(ctx.U, n // b)
        for c in range(1, cmax + 1):
            if b * c > ctx.stepCap:
                LL.append((b, c, b * c))
    if verbose: print(f"n={n}: U={ctx.U} B1={ctx.B1} K={ctx.K} stepCap={ctx.stepCap} |X|={len(X)} |longLow|={len(LL)} pairs={len(X)*len(LL)}", flush=True)
    total = 0.0
    used = 0
    narrow = ctx.narrowProduct
    for (b, c, h) in LL:
        mh = -mu[c] * lam[b]
        for (g, w) in X:
            gh = g * h
            if gh <= narrow: continue
            d = math.gcd(g, h)
            if n % d: continue
            if not low_kept(ctx, g, h): continue
            if g <= ctx.g217_512: continue
            if abs(g - h) <= ctx.n25: continue  # diagonal
            D = count_C(ctx, g, h) - d * n / gh
            total += w * mh * D
            used += 1
    print(f"n={n}: farCount={total:.6e} |farCount|/n={abs(total)/n:.6e} contributing_pairs={used}")
    return total

if __name__ == "__main__":
    import sys
    for n in [int(x) for x in (sys.argv[1:] or ["10000", "20000", "50000"])]:
        run(n, verbose=True)
