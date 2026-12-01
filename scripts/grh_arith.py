import math

xs = [8e9, 1e10, 5e10, 1e11, 2e11, 3e11, 5e11, 1e12]
print("x, required = x/(840 log x), grh_style = sqrt(x) log x, ratio req/grh")
for x in xs:
    req = x / (840 * math.log(x))
    g = math.sqrt(x) * math.log(x)
    print("%.3e  req=%.4e  grh=%.4e  ratio=%.4f" % (x, req, g, req / g))

lo, hi = 1e9, 1e13
for _ in range(300):
    mid = math.sqrt(lo * hi)
    if 840 * math.log(mid) ** 2 < math.sqrt(mid):
        hi = mid
    else:
        lo = mid
print("crossover x where 840*log(x)^2 = sqrt(x): %.6e" % lo)
print("for x below that, sqrt(x)*log(x) exceeds x/(840 log x) -> GRH-type bounds cannot reach 840")
