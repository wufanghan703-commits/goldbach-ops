"""Generate an ECPP (Atkin-Morain) primality certificate with PARI/GP and export it as text.

The desk's Lean checker (`Conjectures.Goldbach.Rfc11Top316AnchorBank`, namespace
`Rfc11Top316Batch`) consumes a list of rows

    Row = (n, a, b, x, y, discInv)

where `n` is prime, `a`/`b` are the short-Weierstrass coefficients of
`y^2 = x^3 + a*x + b` over `Z/n`, `(x, y)` is a point of prime order `q`, and
`discInv = (4*a^3 + 27*b^2)^-1 mod n`.  Consecutive rows must satisfy
`q_i = n_(i+1)`; the last row's `q` is the terminal prime.

PARI's `primecert` gives, per step, the tuple `[N, t, s, q, P]` (Atkin-Morain
parameters `t`, `s`; NOT curve coefficients), while `primecertexport` prints

    N, t, s, a, D, m, q, E = [a4, a6], P = [x, y]

with `m = N + 1 - t` the curve order.  The exported point `P` has order `m`
in general, so the order-`q` point is `Q = (m/q) * P`; `ecpp2lean.py` performs
that conversion.

Usage:
    python ecpp_pari.py N [--gp PATH] [--out FILE] [--stack 4000M]

N may be a decimal literal or a Python expression on integers (e.g. `10**316-55301`).
Exit code 0 means PARI produced a certificate and `primecertisvalid` returned 1.
"""

import argparse
import subprocess
from pathlib import Path

DEFAULT_GP = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\pari\gp.exe"
DEFAULT_OUT = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ecpp\cert_export.txt"


def run_gp(expr: str, out_path: Path, gp: str = DEFAULT_GP, stack: str = "4000M") -> None:
    script = f"""N = {expr};
c = primecert(N);
s = primecertexport(c);
write("{str(out_path).replace(chr(92), chr(92) * 2)}", s);
print("steps=", #c, " chars=", #s, " valid=", primecertisvalid(c));
"""
    script_path = out_path.with_suffix(".gp")
    script_path.write_text(script, encoding="ascii")
    proc = subprocess.run(
        [gp, "-q", "-s", stack, "-f", str(script_path)],
        capture_output=True,
        text=True,
        timeout=3600,
    )
    print(proc.stdout.strip())
    if proc.returncode != 0:
        raise SystemExit(f"gp failed with {proc.returncode}: {proc.stderr.strip()[:2000]}")
    if "valid= 1" not in proc.stdout and "valid=1" not in proc.stdout:
        raise SystemExit("PARI did not certify the input; aborting")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("n", help="decimal literal or integer expression, e.g. 10**316-55301")
    ap.add_argument("--gp", default=DEFAULT_GP)
    ap.add_argument("--out", default=DEFAULT_OUT)
    ap.add_argument("--stack", default="4000M")
    args = ap.parse_args()
    out = Path(args.out)
    out.parent.mkdir(parents=True, exist_ok=True)
    run_gp(args.n, out, args.gp, args.stack)
    print(f"export written to {out}")


if __name__ == "__main__":
    main()
