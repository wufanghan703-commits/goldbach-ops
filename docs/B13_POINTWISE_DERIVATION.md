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

- **A 路线（纯 L²）复核后不成立**：`abs_lowBandCoefficient_le` 给 `|low_m| ≤ τ(m)² log n`，
  而 `low` 的支撑是全体 `m ≤ n`（`a | m, U < a ≤ n^{1/4}` 对几乎所有 m 可取 a=1 不满足，
  但 a 取小素因子时支撑仍是 n 量级），于是 `√(Σ|low_m|²) ≲ n^{1/2} polylog`；
  `band` 的 ℓ² 同样 ≤ `n^{1/2} polylog`；CS 只给 **O(n polylog)**，没有 saving。
  真正需要的 saving 必须来自 minor-arc 上的**相消**（宽弧外指标的集合限制 + 指数和
  二阶导/双线性 Kloosterman 结构），纯 ℓ² 无法给出。
- 已确认 main 的 `B13BilateralVaughanReduction` 内有大量 `DyadicMixedB4*` 引理
  （`abs_lowBandCoefficient_le`、`maximumStep_le_power`、`cutoffs_ordered`、deepStep 分解等）
  可复用，但没有一条汇成 `‖source n‖` 的点态界。

## 修正后的下一步（按优先级）

1. **先形式化"约化到 frozen 残差"的反向**：`saving source ⟺ saving frozenResidual`
   的第二个方向（`saving_frozenResidual_of_saving_source` 已有）；现在把重心放到
   **直接证 `saving frozenResidual` 的算术侧**：四个部件 `farCount/insideHigh/outsideLow/outsideHigh`
   都是显式整数和，逐项 `O(1)`，可以把点态界化归为**解对计数**（每个部件的计数 ≤ n^{1−δ}）。
2. 对 `farCount`：每项 = `C − gcd·n/(gh)`，而 `C` 是模 `gh` 单一同余类在长度 ≈ n 区间内的
   个数，故每项 O(1)；需要证明满足条件的 (i,j) 对数 ≤ n^{1−δ}。
3. 对 `insideHigh/outsideLow/outsideHigh`：`inside` 条件含 `u·vh > 2n^{4097/4096}`、
   `gcd` 上界、平方自由 mask；逐项 0/1，同样化归为计数。
4. 计数问题是 B13 的算术核心（Bézout 区间、mask 交叉格、Det 截断），需要把
   `research/problems/goldbach/routes/signed-factor-windows/split-3.md` 的 FW-9001..9004
   转成 Lean 的计数引理——这是目前唯一"有明确组合结构、不依赖未形式化分析"的方向。


## 规模实测（2026-12-02 18:30，`tools/b13_sizes.py`）

精确整数计算（python，非估算）：

| n | U | B1 | K | stepCap | \|X\| | \|longLow\| | 原始对数 | n^1.578 |
|---|---|---|---|---|---|---|---|---|
| 1e6 | 2 | 31 | 1240 | 798 | 2,527,090 | 189 | 4.78e8 | 2.94e9 |
| 1e7 | 2 | 56 | 4067 | 2168 | 31,114,311 | 614 | 1.91e10 | 1.11e11 |
| 1e8 | 3 | 100 | 13335 | 8826 | 335,403,589 | 2626 | 8.81e11 | 4.21e12 |
| 1e9 | 3 | 177 | 43714 | 23958 | 3,922,852,300 | 8553 | 3.36e13 | 1.59e14 |

结论：`|X| = Θ(n)`（常数 2.5→3.9 缓增），`|longLow| ≈ n^{33/64}/log n`，原始对子数 `Θ(n^{97/64}/log n)`。
`farCount` 每项是单一同余类的区间计数差（`|C − gcd·n/(gh)| ≤ 2`），因此原始上界 ≥ 对子数 ≫ n；
点态 saving 必须来自这些差项在 (i,j) 上的**整体相消**（随机符号启发 ~n^{0.79}），
严格化需要双线性 Möbius 权 × 同余差的 large-sieve 型估计。单靠逐项界或 Cauchy–Schwarz 都不可能。
