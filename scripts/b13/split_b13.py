# Split the frozen b13 statement into named let-definitions and emit a Lean scaffold.
import re, io, json, sys

SRC = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\statement.txt"
OUT = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\B13Defs.lean"

text = io.open(SRC, encoding="utf-8").read()

# top-level let starts: first line starts at col 0, later ones at 4 spaces
starts = [0]
for m in re.finditer(r"\n    let ", text):
    starts.append(m.start() + 4)
# target starts at the final 4-space-indented forall after the last let
tgt = text.find("\n    ∀ ", starts[-1])
if tgt < 0:
    tgt = text.find("\n    ∀", starts[-1])
target_text = text[tgt:].strip()
starts.append(tgt)  # so the last chunk is cut here

chunks = []
for i in range(len(starts) - 1):
    chunk = text[starts[i]:starts[i + 1]].strip()
    if chunk.startswith("let "):
        chunk = chunk[4:]
    chunks.append(chunk)

defs = []
info = []
for ch in chunks:
    # name (and optional type) before the first top-level ':='
    depth = 0
    idx = -1
    for i, c in enumerate(ch):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and ch.startswith(":=", i):
            idx = i
            break
    if idx < 0:
        info.append(("(no :=)", ch[:40]))
        continue
    head = ch[:idx].strip()
    body = ch[idx + 2:].strip()
    defs.append("noncomputable def %s := %s" % (head, body))
    info.append((head, len(body)))

lean = []
lean.append("import Mathlib")
lean.append("")
lean.append("noncomputable section")
lean.append("open scoped BigOperators")
lean.append("open Finset")
lean.append("")
lean.append("namespace B13")
lean.append("")
lean.extend(defs)
lean.append("")
lean.append("def target : Prop := " + target_text)
lean.append("")
lean.append("theorem energy_nonneg (n : ℕ) : 0 ≤ energy n := by")
lean.append("  unfold energy")
lean.append("  exact sq_nonneg _")
lean.append("")
lean.append("theorem mean_nonneg (n H : ℕ) : 0 ≤ mean n H := by")
lean.append("  unfold mean")
lean.append("  apply div_nonneg")
lean.append("  · apply Finset.sum_nonneg")
lean.append("    intro j _")
lean.append("    exact energy_nonneg _")
lean.append("  · positivity")
lean.append("")
lean.append("end B13")
lean.append("")

io.open(OUT, "w", encoding="utf-8", newline="\n").write("\n".join(lean))
print("chunks:", len(chunks), "defs:", len(defs))
for name, ln in info:
    print("  %-20s %d" % (name[:20], ln))
print("target chars:", len(target_text))
print("written:", OUT)
