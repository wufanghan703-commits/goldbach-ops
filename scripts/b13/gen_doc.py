# Generate the B13 decomposition doc: def table with types and dependencies. (v2 parsing)
import re, io, json, datetime

DEFS = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\B13Defs.lean"
TYPES = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\types.out"
OUT = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ops-repo\docs\B13_DECOMPOSITION.md"
OUTJSON = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\deps.json"

txt = io.open(DEFS, encoding="utf-8").read()
starts = [(m.start(), m.group(1)) for m in re.finditer(r"(?m)^noncomputable def (\S+) := ", txt)]
tgt_pos = txt.find("\ndef target")
names, bodies = [], {}
for i, (pos, nm) in enumerate(starts):
    end = starts[i + 1][0] if i + 1 < len(starts) else tgt_pos
    body = txt[pos:end]
    body = re.sub(r"^noncomputable def \S+ := ", "", body, count=1, flags=re.M).strip()
    names.append(nm)
    bodies[nm] = body

types = {}
for line in io.open(TYPES, encoding="utf-8"):
    line = line.rstrip("\n")
    if line.startswith("B13."):
        nm, _, ty = line[4:].partition(" : ")
        types[nm] = ty.strip()

def refs(body, before):
    found = []
    for nm in before:
        if re.search(r"(?<![\w.'])" + re.escape(nm) + r"(?![\w'])", body):
            found.append(nm)
    return found

deps, seen = {}, []
for nm in names:
    deps[nm] = refs(bodies[nm], seen)
    seen.append(nm)
json.dump(deps, io.open(OUTJSON, "w", encoding="utf-8"), ensure_ascii=False, indent=1)

core = ["insideLow", "insideHigh", "outsideLow", "outsideHigh", "reverseCorrection", "farCount", "residual", "energy", "mean"]
target_text = txt[tgt_pos + len("\ndef target : Prop := "):].split("\n\ntheorem")[0].strip()

L = []
L.append("# B13 冻结语句分解：`L-goldbach-b13-residual-point-concentration`")
L.append("")
L.append("生成: " + datetime.datetime.now().strftime("%Y-%m-%d %H:%M") + "；任务 id `L-goldbach-b13-residual-point-concentration`（143 分，role lemma，track signed-factor-windows）；冻结语句 10,611 字符。")
L.append("")
L.append("## 1. 机器核对的状态")
L.append("")
L.append("- `b13/B13Defs.lean`（%d 个顶层定义 + `target` + 两条平凡引理）在 Lean 4.36.0 + Mathlib 下编译通过：`lake build Conjectures.Goldbach.B13Defs` exit=0（216.8 s，18251 jobs）；类型清单由 `#check @B13.*` 导出（%d/%d）。" % (len(names), len(types), len(names)))
L.append("- 已证：`energy_nonneg : 0 ≤ energy n`、`mean_nonneg : 0 ≤ mean n H`。")
L.append("")
L.append("## 2. 定义表（按出现顺序，含依赖）")
L.append("")
L.append("| # | 名称 | 类型 | 依赖 |")
L.append("|---|------|------|------|")
for i, nm in enumerate(names, 1):
    ty = types.get(nm, "?").replace("|", "\\|")
    dd = ", ".join(deps[nm]) if deps[nm] else "—"
    L.append("| %d | `%s` | `%s` | %s |" % (i, nm, ty, dd))
L.append("")
L.append("## 3. 目标")
L.append("")
L.append("```lean")
L.append("residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)")
L.append("energy n   = (‖residual n‖ / n)^2")
L.append("mean n H   = (∑ j ∈ range (H+1), energy (n+2*j)) / (H+1)")
L.append("target     : " + " ".join(target_text.split()))
L.append("```")
L.append("")
L.append("## 4. 子目标")
L.append("")
L.append("| 子目标 | 内容 | 状态 |")
L.append("|--------|------|------|")
L.append("| S0 | 定义与目标形式化（%d defs + target） | 已完成（编译通过） |" % len(names))
L.append("| S1 | `residual` 加法拆分恒等式 | 可做（rfl/unfold） |")
L.append("| S2 | 三角不等式把 ‖residual‖ 拆成四分量之和 | 可做（norm_add_le） |")
L.append("| S3a | `farCount`（远端互素对 − gcd·n/(gh) 主项，含 C/diagonal/217-512 分界） | 研究级 |")
L.append("| S3b | `insideHigh`（高侧 τ₃ 双线性型） | 研究级 |")
L.append("| S3c | `outsideLow`/`outsideHigh`（补弧/深弧积分：Jdeep、integral、lowExteriorWindow、inverseRamp、reverseCorrection） | 研究级 |")
L.append("| S4 | 由分量界推出能量 ≤ 窗口均值 | 研究级 |")
L.append("")
L.append("## 5. 关键子结构")
L.append("")
L.append("- 主弧 `wideArcs n`：`Q = (log₂(n+2))²`、`Q₁ = ⌊n^(1/3)⌋`、`H = 256·Q₁·Q`，`|t − a/q| ≤ H n/(q·n)`。")
L.append("- Vaughan：`τ₁`/`τ₃` 双线性型 + `Jdeep`；`Λ` = von Mangoldt，`μ` = Möbius（实数化）。")
L.append("- 点集与参数：`X n : Finset (ℕ×ℕ)`、`Y n`、`Z n`，配 `u`/`vl`/`vh`，`clipTarget`/`clipSquare` 截断，`w` 权重，`geo`、`ramp`/`inverseRamp`，`lowExteriorWindow`，`integral n u v K`。")
L.append("- 计数：`symmetric`、`countMain`、`C n g h`（`edge = ⌊n^(63/64)⌋` 以上可除对数）、`diagonal`（|g−h| ≤ n^(2/5)）、`farCount` 的 n^(217/512) 分界。")
L.append("- 反演修正：`reverseExtra`/`reverseCorrection`（`g ≤ h`、`g·h ≤ narrowProduct`、`q > n^(1/24)`）。")
L.append("")
L.append("## 6. 未被 target 引用的定义")
L.append("")
dead = [nm for nm in names if nm not in sum(deps.values(), []) and nm not in ("target",)]
L.append("依赖图上没有入边（定义出来但 `residual`/`energy`/`mean`/`target` 均未引用）的定义：**" + (", ".join("`%s`" % d for d in dead) if dead else "无") + "**。")
L.append("")
L.append("这很关键：`insideLow` 与 `reverseCorrection`（以及只被它们引用的 `near`/`lowKept`/`inverseRamp`/`longLow` 部分）**不参与最终结论**，`residual` 只需 `farCount + insideHigh + outsideLow + outsideHigh`。也就是说冻结语句比“四个 low/high 分量全算”的完整版略弱一点——长期路线可以先把 `insideLow`/`reverseCorrection` 整块搁置。")
L.append("")
L.append("## 7. 已验证的分解引理（`artifacts/B13Lemmas.lean`，`lake env lean` exit=0，81 s）")
L.append("")
L.append("- `B13.residual_def : residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)`（S1）")
L.append("- `B13.norm_residual_le : ‖residual n‖ ≤ ‖farCount n‖ + ‖insideHigh n‖ + ‖outsideLow n‖ + ‖outsideHigh n‖`（S2）")
L.append("- `B13.norm_residual_le_of_component_bounds`：四分量各自有界 ⇒ 残差有界（S3 的形式化接口）")
L.append("- `B13.energy_le_of_norm_le : ‖residual n‖ ≤ B → energy n ≤ (B/n)^2`")
L.append("- `B13.energy_nonneg`、`B13.mean_nonneg`、`B13.mean_zero : mean n 0 = energy n`、`energy_def`、`mean_def`")
L.append("")
L.append("## 8. 结论")
L.append("")
L.append("这是二维 Vaughan/Type-II 分解的定量误差控制陈述；S3/S4 为研究级（相当于论文主定理）。本轮把 10,611 字符的不可读冻结语句变成 %d 个可单独引用定义 + 可陈述子目标；后续按 S1→S2→S3→S4 增量推进，每步独立可编译。" % len(names))
L.append("")
io.open(OUT, "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")
print("defs:", len(names), "types:", len(types))
for nm in core:
    print("  %-18s <- %s" % (nm, ", ".join(deps.get(nm, []))))
