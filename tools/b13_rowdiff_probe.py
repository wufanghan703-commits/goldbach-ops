"""Row-set drift between n and n+2j for the b13 frozen residual.

Because every index set in the frozen statement depends on n, the displacement
`frozenResidual n - frozenResidual (n+2j)` is a difference of sums over two
different index sets.  This script measures how many rows enter/leave:

  * X n      = {(a,b) : U < a <= B1, 1 <= b <= n, Lcap < a*b <= n}
  * longLow n = {(b,c) : U < b <= min(n,K), b prime, b ∤ n,
                        1 <= c <= min(U, n//b), c*b > stepCap}

For each n and j it prints |X n|, |X n'|, |X n Δ X n'|, and the same for longLow.
"""
import math
import sys

SIEVE = 20_000_000
primes = None


def build_sieve(limit):
    global primes
    limit = min(limit, SIEVE)
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i::i] = bytearray(len(range(i * i, limit + 1, i)))
    primes = [i for i in range(limit + 1) if is_p[i]]


def isprime(m):
    if m < 2:
        return False
    for p in primes:
        if p * p > m:
            return True
        if m % p == 0:
            return False
    return True


def U(n):
    return math.isqrt(0) if False else int(n ** (1 / 16))


def B1(n):
    # floor(n^(1/4)) exactly
    r = int(n ** 0.25)
    while (r + 1) ** 4 <= n:
        r += 1
    while r ** 4 > n:
        r -= 1
    return r


def K(n):
    # floor(n^(33/64))
    r = int(n ** (33 / 64))
    while (r + 1) ** 64 <= n ** 33:
        r += 1
    while r ** 64 > n ** 33:
        r -= 1
    return r


def Lcap(n):
    r = int(n ** 0.3)
    while (r + 1) ** 10 <= n ** 3:
        r += 1
    while r ** 10 > n ** 3:
        r -= 1
    return r


def stepCap(n):
    return U(n) * int(n ** (111 / 256))


def x_rows(n):
    """dict a -> (bmin, bmax) inclusive, or empty"""
    out = {}
    u, b1, lc = U(n), B1(n), Lcap(n)
    for a in range(u + 1, b1 + 1):
        bmin = lc // a + 1
        bmax = n // a
        if bmax >= bmin and bmax >= 1:
            out[a] = (max(bmin, 1), bmax)
    return out


def x_count(n):
    return sum(bmax - bmin + 1 for (bmin, bmax) in x_rows(n).values())


def x_symdiff(n, n2):
    r1, r2 = x_rows(n), x_rows(n2)
    tot = 0
    for a in set(r1) | set(r2):
        s1 = r1.get(a)
        s2 = r2.get(a)
        if s1 is None:
            tot += s2[1] - s2[0] + 1
        elif s2 is None:
            tot += s1[1] - s1[0] + 1
        else:
            lo = min(s1[0], s2[0])
            hi = max(s1[1], s2[1])
            tot += (hi - lo + 1) - (min(s1[1], s2[1]) - max(s1[0], s2[0]) + 1)
    return tot


def longlow_rows(n):
    """dict b -> (cmin, cmax) for rows present in longLow n."""
    out = {}
    u, k, sc = U(n), min(n, K(n)), stepCap(n)
    for b in range(u + 1, k + 1):
        if not isprime(b) or n % b == 0:
            continue
        cmin = max(1, sc // b + 1)
        cmax = min(u, n // b)
        if cmax >= cmin:
            out[b] = (cmin, cmax)
    return out


def longlow_count(n):
    return sum(cmax - cmin + 1 for (cmin, cmax) in longlow_rows(n).values())


def longlow_symdiff(n, n2):
    r1, r2 = longlow_rows(n), longlow_rows(n2)
    tot = 0
    for b in set(r1) | set(r2):
        s1, s2 = r1.get(b), r2.get(b)
        if s1 is None:
            tot += s2[1] - s2[0] + 1
        elif s2 is None:
            tot += s1[1] - s1[0] + 1
        else:
            lo, hi = min(s1[0], s2[0]), max(s1[1], s2[1])
            tot += (hi - lo + 1) - (min(s1[1], s2[1]) - max(s1[0], s2[0]) + 1)
    return tot


def main():
    ns = [10 ** 5, 10 ** 6, 10 ** 7]
    if len(sys.argv) > 1:
        ns = [int(x) for x in sys.argv[1].split(",")]
    build_sieve(max(ns) * 2)
    print("n,j,|X n|,|X n'|,|X dX'|,|LL n|,|LL n'|,|LL dLL'|,Xdiff/n,LLdiff/n")
    for n in ns:
        jmax = math.isqrt(n)
        for j in [1, max(1, jmax // 10), jmax]:
            n2 = n + 2 * j
            x1, x2 = x_count(n), x_count(n2)
            xd = x_symdiff(n, n2)
            l1, l2 = longlow_count(n), longlow_count(n2)
            ld = longlow_symdiff(n, n2)
            print(f"{n},{j},{x1},{x2},{xd},{l1},{l2},{ld},{xd/n:.4e},{ld/n:.4e}")


if __name__ == "__main__":
    main()
