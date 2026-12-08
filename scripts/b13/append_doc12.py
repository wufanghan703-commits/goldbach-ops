# Append section 12 (S3a counting core) to the B13 doc.
import io

DOC = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ops-repo\docs\B13_DECOMPOSITION.md"
doc = io.open(DOC, encoding="utf-8").read()
if "## 12. S3a 计数核心" in doc:
    print("already")
    raise SystemExit

L = []
L.append("")
L.append("## 12. S3a 计数核心（已用 Lean 证明）")
L.append("")
L.append("`artifacts/B13Count.lean`（`lake env lean` exit=0，51.7 s，`namespace B13Count`）证明：")
L.append("")
L.append("- `lcm_dvd_sub`：若 `t₁ < t₂` 都满足 `g ∣ t`、`h ∣ n - t` 且 `t₂ ≤ n`，则 `lcm g h ∣ t₂ - t₁`。")
L.append("- `divSet n g h = {t ∈ [1, n-1] : g ∣ t ∧ h ∣ n - t}`（`mem_divSet` 特征化）。")
L.append("- `gap_divSet`：`divSet` 的元素两两间隔至少 `lcm g h`（间隔引理）。")
L.append("- `card_divSet_le : (divSet n g h).card ≤ n / lcm g h + 1`（`hg, hh > 0`）。")
L.append("")
L.append("这给出 `farCount` 中 `C n g h` 的上界：statement 里的 `C` 只是 `divSet` 再加 `edge n < t`、`edge n < n - t` 两个过滤条件，因此")
L.append("")
L.append("```")
L.append("C n g h ≤ (divSet n g h).card ≤ n / lcm g h + 1 = gcd(g,h)·n/(g·h) + 1")
L.append("```")
L.append("")
L.append("也就是说 `farCount` 里的 `C n g h - gcd·n/(gh)` 逐点 ≤ 1（上侧）。这正是主项与真实计数之间的组合误差；S3a 剩下的部分是把 `∑ w·μ·Λ·(C − 主项)` 的权重和估到 `o(n)`。")
L.append("")
L.append("下界（`C ≥ n/lcm − O(1)`）需要中国剩余定理构造解，是 S3a 的下一步。")
L.append("")
io.open(DOC, "a", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")
print("appended section 12")
