# 为什么 Mertens 三题此刻不可提交（以及还缺什么）

任务台：`goldbach`，track `explicit-sieve-analytic-inputs`。
本文件记录 2026-12-01 12:00–12:15 的核查结论，供后续接手者复现。

## 1. 目标语句（冻结文本，领取回执原样）

```
let M0 : ℝ := Real.eulerMascheroniConstant
  + ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ));
∀ x : ℝ, Real.exp 10 < x → x ≤ (10 : ℝ) ^ 12 →
  Real.log (Real.log x) + M0 - (2.964e-6 : ℝ) / Real.log x
    ≤ ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  ∧ ∑ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    ≤ Real.log (Real.log x) + M0 + 2 / (Real.sqrt x * Real.log x)
```

对应任务：`L-goldbach-mertens-mid-range-bjv16`（1298 分）。
文件 `lean/Conjectures/Goldbach/MertensMidRangeBjv16.lean`，模块
`Conjectures.Goldbach.MertensMidRangeBjv16`，`imports = [Conjectures.Goldbach.MertensAbelBridge]`。

## 2. 仓库里实际可用的部件

| 模块 | 状态 | 提供了什么 |
| --- | --- | --- |
| `Conjectures.Goldbach.MertensAbelBridge` | 已验收 | 分部求和桥：由 `∀ t ∈ Icc x₀ x, |θ t - t| ≤ E t` 推出 `|Σ_{x₀<p≤x} 1/p - (loglog x - loglog x₀)| ≤ E x/(x log x) + E x₀/(x₀ log x₀) + ∫_{x₀}^{x} E t (log t+1)/(t² log²t)` |
| `Conjectures.Goldbach.MertensSmallRangeCert` | 已验收 | `2 ≤ x ≤ e^10` 的机器证书（201 KB），含 `M0` 的双侧区间与分段 `E_hi` |
| `Conjectures.Goldbach.GmSmoothingKernelMellin` 中的 `theta_error_abs_le_of_zfr_density` | 已验收 | **无条件**（以零点密度/无零区为参数）`2 < x → 3000 ≤ log x → |θ x - x| ≤ 9e-7 * x / log x` |
| `Conjectures.Goldbach.ExplicitPsiSubTheta` | 已验收 | 只给 `ψ x - θ x ≤ log 4 * √x + 2 * x^(1/3) * log x`（平凡界） |
| `RhSchoenfeldPsi` / `RhSchoenfeldPiAssembly` | RH 条件 | 不能用于无条件题 |

关键点：`theta_error_abs_le_of_zfr_density` 的适用范围是 `log x ≥ 3000`，即 **x ≥ e^3000 ≈ 10^1303**。

## 3. 缺口

中段题要求 `e^10 < x ≤ 10^12`。要把它化成 Abel 桥的输入，需要在该区间上的
显式 Chebyshev 误差界，量级约 `1.0001·√t`（brief 原文）或更精细的
`2/(√t log t)`，而仓库里：

- 无条件 θ 界只覆盖 `x ≥ e^3000`；
- `ψ - θ` 的平凡界在 x = 10^12 处积分贡献约 `2·log4/√x ≈ 1.4e-6`，比题目的
  上界 `2/(√x log x) ≈ 7.2e-8` 大一个数量级，不能绕开；
- `Cuts/*.lean` 里 173 处 `|ψ x - x| ≤ …` 全是**假设**（0.94√x、875e-9·x/log x 等），
  不是已证定理。

因此中段（以及尾段 `x > 10^12`）真正缺的是 **Büthe 型显式验证**：
把 `|θ(t) - t|` 在 `[e^10, 10^12]` 上按区间算术逐段核验（约 10^12 量级的零点/分段证书），
或用 BKLNW/BJV 的显式 PNT 误差并形式化其数值输入。这不是胶水活，是数月级工程。

注：任务回执里 `source` 写的是 arXiv:2207.09452，该文实际是
Bordignon–Johnston–Starichkova《An explicit version of Chen's theorem and the linear sieve》，
与 Mertens 无直接关系；任务台的 source 字段疑似错配。

## 4. 处理方式（已执行）

- 2026-12-01 12:15 用 `python tools/goldbach.py release missing_lemma` 释放
  `L-goldbach-mertens-mid-range-bjv16`（reason 位置参数），lease 已删除，分支
  `goldbach/L-goldbach-mertens-mid-range-bjv16/bada9573` 已删除，克隆回到 `main` 且干净；
- 未做任何提交，未创建 PR，未推送公开分支。

## 5. 还能做什么（可发布产出）

1. **尾段部分结果**：用 `theta_error_abs_le_of_zfr_density` + `MertensAbelBridge`
   可以把**尾段不等式在 `x ≥ e^3000` 上无条件证明**（题目要 `x > 10^12`，范围更宽），
   这是一个真正的新定理，可写成模块发布；只是不满足冻结语句，不能提交计分。
2. **归约形式化**：`MertensReduction.lean`（Abel 核积分恒等式）已完成草稿，
   需装回 Lean 4.36.0 + Mathlib 缓存后编译再发布。
3. 等 desk 重开 cut 通道或下调常数（届时的 `MertensSmallRangeCert`-式证书路线可能可行）。
