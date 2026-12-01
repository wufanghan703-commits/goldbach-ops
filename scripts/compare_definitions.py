r"""Compare this repository's `inside` / `Fits` definitions with the desk registry text.

Usage (from a clone of this repository, with a clone of goldbach-proofs nearby):

    python compare_definitions.py --problems ..\goldbach-proofs\research\problems.json \
                                  --ref SquarePackingRefutation.lean

The registry stores the frozen task statement as

    let inside := fun (x y a b X Y : R) => ... ; let fits := fun (n : N) (s : R) => ... ; fits 17 (9351/2000)

and the Lean file in this repository defines `inside` and `Fits` directly.  This
script extracts both bodies, strips the lambda prefixes, specialises `Fin n` to
`Fin 17`, removes whitespace, and reports whether the two are identical.

Exit code 0 means both definitions match; 1 means a difference (the first
differing character is printed); 2 means the input could not be parsed.
"""

import argparse
import io
import json
import re
import sys

TASK_ID = "L-square-packing-seventeen-upper-46755"


def squash(text):
    return re.sub(r"\s+", "", text)


def load_registry(path, task_id=TASK_ID):
    data = json.load(io.open(path, encoding="utf-8-sig"))
    for gap in data["square-packing"]["gaps"]:
        if gap["id"] == task_id:
            return gap
    raise SystemExit("task %s not found in %s" % (task_id, path))


def extract_registry_bodies(statement):
    inside = re.search(r"let inside := (.*?);\s*let fits :=", statement, re.S)
    fits = re.search(r"let fits := (.*?);\s*fits 17", statement, re.S)
    if not inside or not fits:
        raise SystemExit("cannot parse the registry statement")
    return inside.group(1), fits.group(1)


def extract_file_bodies(path):
    text = io.open(path, encoding="utf-8").read()
    inside = re.search(r"abbrev inside \(x y a b X Y : \u211d\) : Prop :=\n\s*(.*?)\n\n", text, re.S)
    fits = re.search(r"def Fits \(s : \u211d\) : Prop :=\n\s*(.*?)\n\n", text, re.S)
    if not inside or not fits:
        raise SystemExit("cannot parse %s" % path)
    return inside.group(1), fits.group(1)


def first_diff(left, right):
    for index in range(min(len(left), len(right))):
        if left[index] != right[index]:
            lo = max(0, index - 60)
            hi = index + 60
            return index, left[lo:hi], right[lo:hi]
    return min(len(left), len(right)), left[-60:], right[-60:]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--problems", required=True, help="path to research/problems.json")
    parser.add_argument("--ref", default="SquarePackingRefutation.lean", help="Lean file to compare")
    parser.add_argument("--task", default=TASK_ID, help="registry task id")
    args = parser.parse_args(argv)

    gap = load_registry(args.problems, args.task)
    reg_inside, reg_fits = extract_registry_bodies(gap["statement"])
    file_inside, file_fits = extract_file_bodies(args.ref)

    reg_inside = re.sub(r"^fun\s*\(x y a b X Y : \u211d\)\s*=>", "", reg_inside.strip())
    reg_fits = re.sub(r"^fun\s*\(n : \u2115\)\s*\(s : \u211d\)\s*=>", "", reg_fits.strip())
    reg_fits = reg_fits.replace("Fin n", "Fin 17")

    ok = True
    for name, left, right in (
        ("inside", reg_inside, file_inside),
        ("Fits", reg_fits, file_fits),
    ):
        a, b = squash(left), squash(right)
        if a == b:
            print("%-6s MATCH (%d characters, whitespace ignored)" % (name, len(a)))
        else:
            ok = False
            index, la, lb = first_diff(a, b)
            print("%-6s DIFFERS at character %d" % (name, index))
            print("  registry: %s" % la)
            print("  file    : %s" % lb)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
