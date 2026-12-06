"""Watch desk verified-imports index for RH/GRH-related modules.

Usage: python tools/check_rh_imports.py
Exit codes: 0 = no new hits, 2 = new RH-related modules appeared (NEW lines printed).
Snapshot is kept next to this script: rh_imports_snapshot.json
"""
import json
import os
import sys
import urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
SNAP = os.path.join(HERE, "rh_imports_snapshot.json")
URL = "https://www.goldbach.tech/verified-imports.json"
KEYWORDS = ("Riemann", "GRH", "grh", "Zeta", "Chebyshev", "PrimeNumber", "Hadamard")


def fetch():
    req = urllib.request.Request(URL, headers={"User-Agent": "goldbach-monitor"})
    with urllib.request.urlopen(req, timeout=90) as r:
        return json.load(r)


def main():
    data = fetch()
    names = set(data.keys())
    hits = sorted(n for n in names if any(k in n for k in KEYWORDS))
    old = set()
    if os.path.exists(SNAP):
        try:
            old = set(json.load(open(SNAP, encoding="utf-8")).get("hits", []))
        except Exception:
            old = set()
    new = [h for h in hits if h not in old]
    print(f"modules={len(names)} hits={len(hits)} new={len(new)}")
    for h in new:
        print("NEW", h)
    with open(SNAP, "w", encoding="utf-8") as f:
        json.dump({"modules": len(names), "hits": hits}, f, ensure_ascii=False, indent=1)
    return 2 if new else 0


if __name__ == "__main__":
    sys.exit(main())
