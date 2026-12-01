#!/usr/bin/env python3
"""Check a published desk task proof against its task id, and optionally rebuild it.

Background
----------
The Open Conjecture Platform (goldbach.tech) names every task by a 24-hex suffix.
For the tasks the desk cuts out of a larger proposition, the suffix is

    sha256(<desk-slug> + "\\n" + statement_text)[:24]

where ``statement_text`` is the proposition of the ``Theorem<hex>`` declaration
with exactly one outer parenthesis layer removed (this is the text the desk
shows as the task statement).  Published proofs live in the desk repository as

    lean/Conjectures/<Desk>/Task<hex>.lean
    lean/Conjectures/Cuts/Task<hex>.lean

so anybody can check, offline and without trusting the submission's author,
that the file proves the proposition the task asks for.

Usage
-----
    python verify_task.py lean/Conjectures/Cuts/Task81f660e4d8a5348830ad2f5e.lean
    python verify_task.py <file> --desk goldbach
    python verify_task.py <file> --compile --lean-dir <checkout>/lean \\
                               --lake D:/lean/toolchains/leanprover--lean4---v4.36.0/bin/lake.exe

Exit code 0 when the file declares a proposition whose hash equals the file's
suffix (and, with ``--compile``, when the file compiles under the given
toolchain and mentions no unexpected axioms in the ``#print axioms`` output).
"""

from __future__ import annotations

import argparse
import hashlib
import io
import os
import re
import subprocess
import sys
import tempfile

TASK_FILE = re.compile(r"Task([0-9a-f]{24})\.lean$")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_RE = re.compile(r"depends on axioms: \[(.*?)\]")

DESKS = [
    "goldbach",
    "square-packing",
    "twin-primes",
    "quadratic-primes",
    "log-rank",
    "no-three-in-line",
    "joshi-abc",
    "hash-collision-lab",
]


def strip_one_paren(text: str) -> str:
    text = text.strip()
    if text.startswith("(") and text.endswith(")"):
        # only strip if the first parenthesis really closes at the very end
        depth = 0
        for index, char in enumerate(text):
            if char == "(":
                depth += 1
            elif char == ")":
                depth -= 1
                if depth == 0:
                    if index == len(text) - 1:
                        return text[1:-1].strip()
                    return text
    return text


def declared_proposition(text: str, theorem_name: str) -> str | None:
    """Return the type text of ``theorem_name`` (binders included, colon excluded)."""
    start = text.find("theorem " + theorem_name)
    if start < 0:
        # the declaration may be written with the full namespace spelled out
        start = text.find(theorem_name)
        if start < 0:
            return None
    rest = text[start:]
    match = re.match(r"(?:theorem\s+)?" + re.escape(theorem_name) + r"\b", rest)
    if not match:
        return None
    rest = rest[match.end():]
    index = 0
    while True:
        while index < len(rest) and rest[index] in " \t\r\n":
            index += 1
        if index < len(rest) and rest[index] in "([{":
            depth = 0
            cursor = index
            while cursor < len(rest):
                if rest[cursor] in "([{":
                    depth += 1
                elif rest[cursor] in ")]}":
                    depth -= 1
                    if depth == 0:
                        cursor += 1
                        break
                cursor += 1
            index = cursor
            continue
        break
    if index >= len(rest) or rest[index] != ":":
        return None
    body = rest[index + 1:]
    cut = body.rfind(":=")
    if cut < 0:
        return None
    return body[:cut].strip()


def theorem_name_of(text: str, hexid: str) -> str:
    match = re.search(r"theorem\s+((?:[A-Za-z_][A-Za-z0-9_'.]*\.)?Task" + hexid + r")\b", text)
    if match:
        return match.group(1)
    return "Task" + hexid


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("file", help="published Task<hex>.lean file")
    parser.add_argument("--desk", choices=DESKS, help="desk slug (default: inferred from the path)")
    parser.add_argument("--compile", action="store_true", help="also rebuild the file")
    parser.add_argument("--lean-dir", help="the desk checkout's lean/ directory (for --compile)")
    parser.add_argument("--lake", help="path to the pinned lake executable (for --compile)")
    parser.add_argument("--timeout", type=int, default=7200)
    args = parser.parse_args(argv)

    name = os.path.basename(args.file)
    match = TASK_FILE.search(name)
    if not match:
        print("not a Task<24-hex>.lean file:", name)
        return 2
    hexid = match.group(1)

    text = io.open(args.file, encoding="utf-8", errors="replace").read()
    theorem = theorem_name_of(text, hexid)
    proposition = declared_proposition(text, theorem)
    if proposition is None:
        print("could not locate the proposition of", theorem)
        return 2

    desk = args.desk
    infer_note = ""
    if desk is None:
        # The desk slug is not visible in the path of a published proof, so try
        # every slug and report the one that reproduces the suffix.
        found = []
        for candidate_desk in DESKS:
            for value in {strip_one_paren(proposition), proposition.strip()}:
                digest = hashlib.sha256((candidate_desk + "\n" + value).encode("utf-8")).hexdigest()[:24]
                if digest == hexid:
                    found.append(candidate_desk)
                    break
        if found:
            desk = found[0]
            infer_note = " (inferred from the hash; candidates: %s)" % ", ".join(sorted(set(found)))
        else:
            desk = "goldbach"
            infer_note = " (no slug reproduces the suffix; defaulting)"

    candidates = {"one-paren-stripped": strip_one_paren(proposition)}
    if candidates["one-paren-stripped"] != proposition.strip():
        candidates["raw"] = proposition.strip()
    candidates["whitespace-collapsed"] = re.sub(r"\s+", " ", proposition).strip()

    matched = None
    for variant, value in candidates.items():
        digest = hashlib.sha256((desk + "\n" + value).encode("utf-8")).hexdigest()[:24]
        if digest == hexid:
            matched = variant
            break

    print("file        :", name)
    print("desk        :", desk)
    print("theorem     :", theorem)
    print("proposition : %d characters" % len(proposition))
    if matched:
        print("statement   : MATCH (%s variant)" % matched)
    else:
        print("statement   : NO MATCH under the known conventions")
        for variant, value in candidates.items():
            digest = hashlib.sha256((desk + "\n" + value).encode("utf-8")).hexdigest()[:24]
            print("   %-22s -> %s" % (variant, digest))

    status = 0 if matched else 1

    if args.compile:
        if not args.lean_dir or not args.lake:
            print("--compile needs --lean-dir and --lake")
            return 2
        with tempfile.TemporaryDirectory() as tmp:
            copy = os.path.join(tmp, name)
            body = text.rstrip() + "\n\n#print axioms %s\n" % theorem
            io.open(copy, "w", encoding="utf-8", newline="\n").write(body)
            command = [args.lake, "env", "lean", copy]
            env = dict(os.environ)
            env.setdefault("ELAN_HOME", os.path.dirname(os.path.dirname(os.path.dirname(args.lake))))
            print("compiling (timeout %ds) ..." % args.timeout)
            proc = subprocess.run(command, cwd=args.lean_dir, env=env,
                                  capture_output=True, text=True, encoding="utf-8", errors="replace",
                                  timeout=args.timeout)
            if proc.returncode != 0:
                print("compile     : FAILED (exit %d)" % proc.returncode)
                print(proc.stdout[-3000:])
                print(proc.stderr[-3000:])
                return 1
            print("compile     : OK (exit 0)")
            for axioms in AXIOM_RE.findall(proc.stdout):
                used = {a.strip() for a in axioms.split(",") if a.strip()}
                extra = used - ALLOWED_AXIOMS
                print("axioms      :", sorted(used), "UNEXPECTED" if extra else "")
                if extra:
                    status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
