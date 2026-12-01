"""Generate an ECPP primality certificate with PARI/GP and parse it.

The desk's Rfc11Top316AnchorBank checker (Conjectures.Goldbach.Rfc11Top316AnchorBank)
expects a chain of rows (n, a, b, x, y, discInv) where the curve is
y^2 = x^3 + a*x + b over Z/n, the point (x, y) has prime order q, and
4n < (q-1)^2.  PARI's primecert produces exactly this chain; this script
exports it in the documented text form (primecertexport) and parses the
blocks into JSON.

Usage:
    python ecpp_pari.py <N decimal> <out.json> [--gp PATH] [--stack 2000M]

Requires gp.exe (PARI/GP >= 2.15).  Everything here is a thin driver: the
mathematics and the certificate format are PARI's.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile


GP_SCRIPT = """c = primecert({n});
s = primecertexport(c);
write("{txt}", s);
quit;
"""


def run_gp(gp, n, stack="2000M"):
    with tempfile.TemporaryDirectory() as td:
        txt = os.path.join(td, "cert.txt").replace("\\", "/")
        script = os.path.join(td, "gen.gp")
        with open(script, "w", encoding="ascii", newline="\n") as fh:
            fh.write(GP_SCRIPT.format(n=n, txt=txt))
        proc = subprocess.run(
            [gp, "-q", "-f", "-s", stack, script],
            capture_output=True, text=True, timeout=3600,
        )
        if proc.returncode != 0:
            sys.stderr.write(proc.stderr[-4000:])
            raise SystemExit("gp failed")
        with open(txt, encoding="ascii") as fh:
            return fh.read()


BLOCK = re.compile(r"\[(\d+)\]\s*\n(.*?)(?=\n\[\d+\]|\Z)", re.S)


def parse(text):
    steps = []
    for idx, body in BLOCK.findall(text):
        fields = {}
        for line in body.splitlines():
            line = line.strip()
            m = re.match(r"([A-Za-z]+)\s*=\s*(.*)$", line)
            if not m:
                continue
            key, val = m.group(1), m.group(2).strip()
            if val.startswith("["):
                val = [int(tok.strip()) for tok in val.strip("[]").split(",") if tok.strip()]
            else:
                val = int(val)
            fields[key] = val
        if "N" not in fields:
            continue
        e = fields.get("E")
        p = fields.get("P")
        if not e or not p or len(e) != 2 or len(p) != 2:
            raise SystemExit("unexpected certificate block: " + repr(fields))
        steps.append({
            "n": fields["N"],
            "a": e[0],
            "b": e[1],
            "q": fields["q"],
            "x": p[0],
            "y": p[1],
        })
    steps.sort(key=lambda s: -s["n"])
    return steps


def check_chain(steps):
    """Cheap sanity checks mirroring the desk's validator."""
    for i, s in enumerate(steps):
        n, a, b = s["n"], s["a"], s["b"]
        if n % 6 not in (1, 5):
            raise SystemExit(f"row {i}: n % 6 != 1,5")
        # on curve
        if (s["y"] * s["y"] - (s["x"] ** 3 + a * s["x"] + b)) % n != 0:
            raise SystemExit(f"row {i}: point not on curve")
        disc = (4 * a ** 3 + 27 * b ** 2) % n
        if disc == 0:
            raise SystemExit(f"row {i}: zero discriminant")
        q = s["q"]
        if 4 * n >= (q - 1) ** 2:
            raise SystemExit(f"row {i}: q too small for Hasse bound")
        if i + 1 < len(steps) and steps[i + 1]["n"] != q:
            raise SystemExit(f"row {i}: chain break (next n != q)")
    return True


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("n")
    ap.add_argument("out")
    ap.add_argument("--gp", default=os.environ.get("GP", r"D:\CR400BF-5033\goldbach-env\ecpp\pari\gp.exe"))
    ap.add_argument("--stack", default="2000M")
    args = ap.parse_args()
    text = run_gp(args.gp, args.n, args.stack)
    steps = parse(text)
    check_chain(steps)
    payload = {"target": int(args.n), "terminal": steps[-1]["q"], "steps": steps}
    with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(payload, fh, indent=1)
    print(f"steps={len(steps)} terminal={steps[-1]['q']} -> {args.out}")


if __name__ == "__main__":
    main()
