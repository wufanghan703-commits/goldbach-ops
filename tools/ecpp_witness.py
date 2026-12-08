#!/usr/bin/env python3
"""Generate Lean `primality (cert := .witnesses [...])` Lucas witnesses for an ECPP
terminal, automatically.

Usage:
    python tools/ecpp_witness.py EXPORT.txt [--max-depth D]

It reads the last `q` of a `primecertexport` text file, factors q-1 with PARI/GP,
finds a primitive root mod q, and recursively emits `.lucas { root := ..., primeFactors := [...] }`
entries (ascending prime factors of n-1) for q and for every prime factor of q-1 that is
too large to be discharged by `norm_num`/`decide`.

The output is a single Lean snippet, e.g.

    primality (cert := .witnesses [
      .lucas { root := 7, primeFactors := [2, 3, 11, 13, 722027, 981011] },
      .lucas { root := 2, primeFactors := [2, 361013] },
      ... ])

Validated against the desk's hand-written witness list for 7900561452378739.
"""
import argparse
import os
import re
import subprocess
import sys

GP = os.environ.get("GP", r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\pari\gp.exe")

# primes below this bound are discharged by the certificate machinery itself
SMALL = 1000


def factor(n: int) -> dict[int, int]:
    """Factor n with PARI/GP."""
    script = f"print(factor({n}));"
    tmp = os.path.join(os.environ.get("TEMP", "."), "_ecpp_factor.gp")
    with open(tmp, "w") as f:
        f.write(script + "\n")
    out = subprocess.run([GP, "-q", "-f", tmp], capture_output=True, text=True).stdout
    out = out.replace("\n", " ")
    m = re.search(r"\[([^\]]*)\]", out)
    if not m:
        raise SystemExit(f"cannot parse factor output: {out[:200]}")
    res = {}
    for pm, em in re.findall(r"(\d+),\s*(\d+)", m.group(1)):
        res[int(pm)] = int(em)
    return res


def primitive_root(n: int, fac: dict[int, int]) -> int | None:
    for a in range(2, 200):
        if pow(a, n - 1, n) != 1:
            continue
        if all(pow(a, (n - 1) // p, n) != 1 for p in fac):
            return a
    return None


def witnesses(n: int, depth: int = 0, max_depth: int = 12) -> list[str]:
    """Return [witness for n] ++ witnesses for its large prime factors (ascending)."""
    fac = factor(n - 1)
    # validate the factorization
    prod = 1
    for p, e in fac.items():
        prod *= p ** e
    if prod != n - 1:
        raise SystemExit(f"factor({n}-1) incomplete: {fac}")
    a = primitive_root(n, fac)
    if a is None:
        raise SystemExit(f"no primitive root found mod {n}")
    primes = sorted(fac)
    out = [".lucas { root := %d, primeFactors := [%s] }" % (a, ", ".join(map(str, primes)))]
    if depth >= max_depth:
        return out
    for p in primes:
        if p > SMALL:
            out.extend(witnesses(p, depth + 1, max_depth))
    return out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("export")
    ap.add_argument("--max-depth", type=int, default=12)
    args = ap.parse_args()

    text = open(args.export, encoding="utf-8").read()
    qs = [int(x) for x in re.findall(r'q\s*=\s*"(\d+)"', text)]
    if not qs:
        qs = [int(x) for x in re.findall(r'q\s*=\s*(\d+)', text)]
    if not qs:
        raise SystemExit("no q found in export")
    terminal = qs[-1]
    print(f"// terminal q = {terminal}", file=sys.stderr)
    ws = witnesses(terminal, max_depth=args.max_depth)
    print("primality (cert := .witnesses [")
    for i, w in enumerate(ws):
        sep = "," if i + 1 < len(ws) else ""
        print(f"  {w}{sep}")
    print("])")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
