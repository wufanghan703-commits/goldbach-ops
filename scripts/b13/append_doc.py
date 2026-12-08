# Append sections 9-11 (target reduction, active core, S3 sub-goals) to the B13 doc.
import io, json

DOC = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ops-repo\docs\B13_DECOMPOSITION.md"
DEPS = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\deps.json"

doc = io.open(DOC, encoding="utf-8").read()
if "## 9. 目标归约" in doc:
    print("already appended")
    raise SystemExit

deps = json.load(io.open(DEPS, encoding="utf-8"))

def closure(roots):
    seen, stack = set(), list(roots)
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        stack.extend(deps.get(x, []))
    return seen

core = closure(["residual", "energy", "mean"])
unused = [k for k in deps if k not in core]

L = []
L.append("")
L.append("## 9. 目标归约（已用 Lean 验证）")
L.append("")
L.append("`artifacts/B13Goals.lean`（`lake build Conjectures.Goldbach.B13Goals` exit=0，147.8 s）证明：")
L.append("")
L.append("- `B13.target_of_residual_sublinear : (∀ e > 0, ∃ N, ∀ n ≥ N, ‖residual n‖ < e·n) → target`")
L.append("- `B13.residual_sublinear_of_components`：四个分量各自 `o(n)` ⇒ 残差 `o(n)`")
L.append("- `B13.target_of_component_sublinear`：四个分量各自 `o(n)` ⇒ 冻结目标 `target`")
L.append("")
L.append("推理链条（关键一步是已有 `mean_nonneg`）：`mean n n.sqrt ≥ 0`，所以只要 `energy n → 0`（即 `‖residual n‖ = o(n)`，取代入 e:=√e 的次线性界），就有对足够大的 n：")
L.append("")
L.append("```lean")
L.append("energy n = (‖residual n‖/n)^2 < (√e)^2 = e ≤ mean n n.sqrt + e")
L.append("```")
L.append("")
L.append("**因此冻结目标不再需要“窗口平均化”论证**：它被严格归约为四个分量的逐点次线性估计。")
L.append("")
L.append("## 10. 活跃核心")
L.append("")
L.append("`target` 的传递闭包（`residual`/`energy`/`mean` 所需定义）共 **%d / 78** 个；未被引用的 **%d** 个是：%s。" % (len(core), len(unused), ", ".join("`%s`" % u for u in unused)))
L.append("")
L.append("各分量的闭包规模：`farCount` 36、`insideHigh` 39、`outsideLow` 32、`outsideHigh` 37。注意 `τ₁`、`τ₃`、`Jdeep`、`insideLow`、`reverseCorrection` 全部落在未引用集合里——冻结语句实际**不含** Vaughan 双线性项与 low 侧内部项。")
L.append("")
L.append("## 11. 剩余子目标（S3a–d，精确形式）")
L.append("")
L.append("全部写成一阶形式（`B13Goals.lean` 里的假设形式）：")
L.append("")
L.append("| 子目标 | Lean 形式 | 数学内容 |")
L.append("|--------|-----------|----------|")
L.append("| S3a | `∀ e>0, ∃N, ∀n≥N, ‖farCount n‖ < e*n` | 远端互素对数 `C n g h` 与主项 `gcd(g,h)·n/(gh)` 的计数误差（Type-I/除数问题，含 `edge=⌊n^(63/64)⌋`、`diagonal`、`n^(217/512)` 分界） |")
L.append("| S3b | `∀ e>0, ∃N, ∀n≥N, ‖insideHigh n‖ < e*n` | 高侧内部区 `∑_{i,j} w·μ·FPrime·integral` 的双线性指数和估计（Type-II） |")
L.append("| S3c | `∀ e>0, ∃N, ∀n≥N, ‖outsideLow n‖ < e*n` | 低侧补弧 `lowExteriorWindow` 上的贡献（大筛/分部积分，指数窗口 `stepCap`/`targetCut`/`expandedCap`） |")
L.append("| S3d | `∀ e>0, ∃N, ∀n≥N, ‖outsideHigh n‖ < e*n` | 高侧补弧 `integral`+`outside` 条件上的贡献 |")
L.append("")
L.append("四条都是论文级估计（相当于 Type I/II 误差项的 `o(n)` 控制），是本任务长期工作的主体；S1/S2/S4 已完成，接口已用 Lean 固定。")
L.append("")
io.open(DOC, "a", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")
print("appended; core", len(core), "unused", len(unused))
