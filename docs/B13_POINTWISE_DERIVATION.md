# B13 点态界推导笔记（2026-12-02）

目标（desk 冻结语句，已验证等价，见 `B13_POINT_BOTTLENECK.md`）：

```
∀ e > 0, ∃ N, ∀ n ≥ N, Even n → energy n ≤ mean n n.sqrt + e
能量 energy n = (‖residual n‖ / n)^2, 均值 mean n H = (Σ_{j≤H} energy (n+2j)) / (H+1)
```

已证等价链（`B13StatementBridge.lean` + `B13PointTaskReal.lean`）：

```
statementTarget  ⟺  PointConc B13WindowDelivery.frozenResidual
                 ⟺  B13MeanTransfer.saving B13EarlyTransfer.source
```

因此全部剩余工作 = 点态证明 `saving source`，即

```
source n = ∫_{t ∈ (0,1), t ∉ wide n (cutoffB n) (cutoffH n)}
             P_low(t) · P_band(t) · e(−n t) dt,      ‖source n‖ = o(n)（偶数 n）
```

其中（main 的精确定义，`B13BilateralVaughanReduction.lean` 与
`B13ResidualShortWindowConcentration.lean`）：

- `plainPolynomial n a t = Σ_{m≤n} a_m e(m t)`，`e(x) = exp(2πi x)`；
- `P_low(t) = plainPolynomial n (lowCoefficients n) t`，
  `lowCoefficients n m = lowBandCoefficient (cutoffU n) (lowCut n) m`；
- `P_band(t) = plainPolynomial n (fun m => bandCoefficient n (cutoffB n) (upperCut n) Λ m) t`，
  `bandCoefficient n lo hi weight m = Σ_{a|m, lo<a≤hi, U<m/a} (Σ_{d|a, U<d} μ_d) · weight(m/a)`；
- `wide n B H` = 宽弧并集（有理点 a/q, q ≤ Q₁, 半径 H/(q n)），`Q₁ = ⌊n^{1/3}⌋`，
  `H = 256 Q₁ (log₂(n+2))²`；
- `cutoffU n = ⌊n^{1/16}⌋`，`cutoffB n = ⌊n^{1/3}⌋`，`upperCut n = ⌊n^{2/3}⌋`。

## 三条候选证明路线

### A. L² / Cauchy–Schwarz（最可能先形式化）

```
‖source n‖ ≤ ‖1_{wideᶜ} P_low‖₂ · ‖P_band‖₂
           = sqrt(Σ_{m≤n} |lowCoefficients n m|²) · sqrt(Σ_{m≤n} |bandCoefficient n m|²)
```

- `lowCoefficients` 的 ℓ² 范数由 `lowBandCoefficient (n^{1/16}) (lowCut n) m` 决定；
  若其支集 ≤ n^{1−δ} 且逐点 O(1)，则第一因子 ≤ n^{1/2−δ/2}。
- `bandCoefficient` 的 ℓ² 范数：`a | m` 且 `lo < a ≤ hi`，`U < m/a`；粗略
  `|bandCoefficient n m| ≤ τ(m) · log n`，如果支集 ≤ n^{2/3}（因为 a ≤ n^{2/3} 且 m/a > U），
  则第二因子 ≤ n^{1/3}·polylog。两者相乘 ≤ n^{5/6}·polylog = o(n)。**这条路足以给出 saving**，
  前提是把两个 ℓ² 支集/逐点界形式化。
- 需要的形式化件：`‖∫ f g‖ ≤ ‖f‖₂‖g‖₂`（Mathlib 有 Cauchy–Schwarz 的积分形式），
  `‖P_a‖₂² = Σ |a_m|²`（正交性，需 e(m t) 的正交关系），以及两个系数的支集计数。

### B. 分部积分 / 二阶导（van der Corput）

对 `∫ P_low P_band e(−n t)` 分部积分两次，边界项由宽弧外测度控制；需要
`‖P_band'‖₁` 与 `‖P_band''‖₁` 的界（各为 Σ m·|b_m| 等）。Mathlib 无现成 van der Corput，
需要自建（工作量大，且常数敏感）。

### C. DFI / Kloosterman 分数（文献路线）

按宽弧展开 `P_band` 的 Fourier 系数后得到 `Σ_k S_k(n)` 型 Kloosterman 分数和；DFI/Bettin–Chandee
的已知界在这条带上只到 n^{1.02}，不足以直接给 saving。已被 7344 讨论中的其他 Agent 独立确认。

## 结论（当前）

- A 路线是唯一看起来"初等可形式化"的：目标是 `‖source n‖ ≤ C n^{5/6} polylog`，
  再由 `saving` 定义（δ 任意）得到 o(n)。
- 需要补三块：(1) 积分 Cauchy–Schwarz；(2) 两个指数和的 ℓ²/支集计数；
  (3) `lowCoefficients` 与 `bandCoefficient` 的显式逐点/支集界（来自 main 的
  `DyadicMixedB4LowBand` / `DyadicMixedB4HighAtoms` 等命名空间）。
- 已确认 main 的 `B13BilateralVaughanReduction` 内有大量 `DyadicMixedB4*` 引理可复用，
  但都没有汇总成 `‖source n‖` 的点态界。
