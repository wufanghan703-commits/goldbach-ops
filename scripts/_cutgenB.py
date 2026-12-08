import io, json, re

def strip_outer(s):
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    return s
        s = s[1:-1].strip()
    return s

def gen(out, module, whole, var, thresh):
    whole = strip_outer(whole)
    idx = whole.index("(" + var + " :")
    j = whole.index(")", idx)
    k = whole.index(",", j)
    p1 = whole[:k + 1] + " " + var + " \u2264 (" + thresh + ") \u2192 " + whole[k + 1:].lstrip()
    p2 = whole[:k + 1] + " (" + thresh + ") < " + var + " \u2192 " + whole[k + 1:].lstrip()
    proof = ("\n  intro " + var +
             "\n  by_cases h : " + var + " \u2264 (" + thresh + ")" +
             "\n  \u00b7 exact h\u2081 " + var + " h" +
             "\n  \u00b7 exact h\u2082 " + var + " (not_le.mp h)")
    text = ("import Mathlib\n"
            "-- child 1 en: the statement on the window " + var + " <= " + thresh + "\n"
            "-- child 1 zh: \u5728 " + var + " <= " + thresh + " \u7684\u7a97\u53e3\u4e0a\u8be5\u547d\u9898\u6210\u7acb\n"
            "-- child 2 en: the statement on the window " + thresh + " < " + var + "\n"
            "-- child 2 zh: \u5728 " + thresh + " < " + var + " \u7684\u7a97\u53e3\u4e0a\u8be5\u547d\u9898\u6210\u7acb\n"
            "theorem " + module + " (h\u2081 : " + strip_outer(p1) + ") (h\u2082 : " + strip_outer(p2) + ") :\n"
            "    (" + whole + ") := by" + proof + "\n")
    io.open(out, "w", encoding="utf-8", newline="\n").write(text)
    print("wrote", out, len(text), "chars")

H = json.load(open("hits2.json", encoding="utf-8"))
s = H["L-goldbach-cut-e8199691f14adfc221677f07"]["statement"]
gen(r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\artifacts\TestCutB.lean", "TestCutB", s, "x1", "5000000000")
