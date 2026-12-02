"""B13 residual: cardinality of X and longLow (exact integer arithmetic).

For n = 1e6..1e9 this prints U, B1, K, Lcap, stepCap and the exact sizes of
X n = {(a,b) : U < a <= B1, 1 <= b <= n, Lcap < a*b <= n}
longLow n = {(b,c) in Y (prime b, b does not divide n) : b*c > stepCap}
together with the raw pair count |X|*|longLow| and n^1.578 for comparison.
"""
import math

def iroot(n, k):
    x = int(round(n ** (1.0 / k)))
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x

def primes_upto(m):
    sieve = bytearray([1]) * (m + 1)
    if m >= 0:
        sieve[0] = 0
    if m >= 1:
        sieve[1] = 0
    for i in range(2, int(m ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = b"\x00" * len(range(i * i, m + 1, i))
    return [i for i in range(m + 1) if sieve[i]]

def sizes(n):
    U = iroot(n, 16)
    B1 = iroot(n, 4)
    K = math.floor(n ** (33 / 64))
    Lcap = math.floor(n ** (3 / 10))
    stepCap = U * math.floor(n ** (111 / 256))
    x_count = 0
    for a in range(U + 1, B1 + 1):
        lo = max(1, Lcap // a + 1)
        hi = n // a
        if hi >= lo:
            x_count += hi - lo + 1
    lo_count = 0
    for b in primes_upto(min(n, K)):
        if b <= U:
            continue
        cmax = min(U, n // b)
        if cmax < 1:
            continue
        lo = max(1, stepCap // b + 1)
        if cmax >= lo:
            lo_count += cmax - lo + 1
    return U, B1, K, Lcap, stepCap, x_count, lo_count

if __name__ == "__main__":
    for n in (10**6, 10**7, 10**8, 10**9):
        U, B1, K, Lcap, stepCap, xc, yc = sizes(n)
        print(f"n={n}: U={U} B1={B1} K={K} Lcap={Lcap} stepCap={stepCap} "
              f"|X|={xc} |longLow|~{yc} pairs~{xc*yc} n^1.578={n**1.578:.3g}")
