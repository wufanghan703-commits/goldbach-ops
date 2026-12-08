import json

STEPS = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\steps316.json"
OUT = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens\lean\Conjectures\Goldbach\Ecpp316Gen.lean"


def factor(n):
    fs = []
    d = 2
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
    for w in range(2, 500):
        if pow(w, p - 1, p) != 1:
            continue
        if all(pow(w, (p - 1) // q, p) != 1 for q, _ in facs):
            return w
    raise ValueError("no witness %d" % p)


steps = json.load(open(STEPS, encoding="utf-8"))
rows = []
for st in steps:
    N, t, s, a, x, y = st["N"], st["t"], st["s"], st["a"], st["x"], st["y"]
    a4 = a % N
    a6 = (y * y - x * x * x - a * x) % N
    d = (4 * a4 ** 3 + 27 * a6 ** 2) % N
    di = pow(d, -1, N)

    def add(P, Q):
        if P is None: return Q
        if Q is None: return P
        (px, py), (qx, qy) = P, Q
        if px == qx and (py + qy) % N == 0: return None
        if px == qx and py == qy:
            lam = (3 * px * px + a4) * pow(2 * py, -1, N) % N
        else:
            lam = (qy - py) * pow((qx - px) % N, -1, N) % N
        rx = (lam * lam - px - qx) % N
        ry = (lam * (px - rx) - py) % N
        return (rx, ry)

    R, B, k = None, (x % N, y % N), s
    while k:
        if k & 1: R = add(R, B)
        B = add(B, B); k >>= 1
    rows.append((N, a4, a6, R[0], R[1], di))

N0, t0, s0 = steps[-1]["N"], steps[-1]["t"], steps[-1]["s"]
terminal = (N0 + 1 - t0) // s0

certs, todo = {}, [terminal]
order = []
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
order = order[::-1]  # deepest first

out = ["import Conjectures.Goldbach.Rfc11Top316AnchorBank", "", "open Rfc11Top316Batch", "",
       "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
       "theorem terminal_prime : Nat.Prime %d := by" % terminal,
       "  primality (cert := .witnesses ["]
entries = []
for p in order:
    w, fs = certs[p]
    entries.append("    .lucas { root := %d, primeFactors := [%s] }"
                   % (w, ", ".join(str(q) for q, _ in fs)))
out.append(",\n".join(entries) + "])")
out += ["", "def rows : List Row := ["]
for i, r in enumerate(rows):
    sep = "," if i + 1 < len(rows) else "]"
    out.append("  \u27e8%d, %d, %d, %d, %d, %d\u27e9%s" % (r + (sep,)))
out += ["", "set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
        "theorem ten_pow_316_sub_55301_prime : Nat.Prime %d :=" % steps[0]["N"],
        "  prime_of_checked_rows (terminal := %d) (rows := rows) terminal_prime (by decide)" % terminal]
open(OUT, "w", encoding="utf-8", newline="\n").write("\n".join(out) + "\n")
print("order", order, "rows", len(rows))
