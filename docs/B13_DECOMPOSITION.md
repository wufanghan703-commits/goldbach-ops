# B13 冻结语句分解：`L-goldbach-b13-residual-point-concentration`

生成: 2026-12-02 01:34；任务 id `L-goldbach-b13-residual-point-concentration`（143 分，role lemma，track signed-factor-windows）；冻结语句 10,611 字符。

## 1. 机器核对的状态

- `b13/B13Defs.lean`（78 个顶层定义 + `target` + 两条平凡引理）在 Lean 4.36.0 + Mathlib 下编译通过：`lake build Conjectures.Goldbach.B13Defs` exit=0（216.8 s，18251 jobs）；类型清单由 `#check @B13.*` 导出（75/78）。
- 已证：`energy_nonneg : 0 ≤ energy n`、`mean_nonneg : 0 ≤ mean n H`。

## 2. 定义表（按出现顺序，含依赖）

| # | 名称 | 类型 | 依赖 |
|---|------|------|------|
| 1 | `E` | `?` | — |
| 2 | `S` | `ℕ → (ℕ → ℝ) → ℝ → ℂ` | E |
| 3 | `Q` | `ℕ → ℕ` | — |
| 4 | `Q₁` | `ℕ → ℕ` | — |
| 5 | `H` | `ℕ → ℕ` | Q, Q₁ |
| 6 | `wideArcs` | `ℕ → Set ℝ` | Q₁, H |
| 7 | `Λ` | `ArithmeticFunction ℝ` | — |
| 8 | `μ` | `ℕ → ℝ` | — |
| 9 | `U` | `ℕ → ℕ` | — |
| 10 | `B₁` | `ℕ → ℕ` | — |
| 11 | `B₂` | `ℕ → ℕ` | — |
| 12 | `B₃` | `ℕ → ℕ` | — |
| 13 | `τ₁` | `ℕ → ℕ → ℝ` | Λ, μ, U, B₁ |
| 14 | `τ₃` | `ℕ → ℕ → ℝ` | Λ, μ, U, B₂, B₃ |
| 15 | `Jdeep` | `ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℂ` | E, S, wideArcs |
| 16 | `M` | `ArithmeticFunction ℝ` | — |
| 17 | `PL` | `ℕ → ℕ` | — |
| 18 | `PR` | `ℕ → ℕ` | — |
| 19 | `K` | `ℕ → ℕ` | — |
| 20 | `Lcap` | `ℕ → ℕ` | — |
| 21 | `split` | `ℕ → ℕ` | — |
| 22 | `stepCap` | `ℕ → ℕ` | U |
| 23 | `FPrime` | `ℕ → ℕ → ℝ` | Λ, M |
| 24 | `u` | `ℕ × ℕ → ℕ` | — |
| 25 | `vl` | `(_ : ℕ) × ℕ → ℕ` | — |
| 26 | `vh` | `(_ : ℕ) × ℕ × ℕ → ℕ` | — |
| 27 | `X` | `ℕ → Finset (ℕ × ℕ)` | U, B₁, Lcap, u |
| 28 | `Y` | `ℕ → Finset ((_ : ℕ) × ℕ)` | U, K |
| 29 | `Z` | `ℕ → Finset ((_ : ℕ) × ℕ × ℕ)` | U, B₂, K, split, vh |
| 30 | `geo` | `ℕ → ℕ → ℕ → ℝ → ℂ` | E |
| 31 | `w` | `ℕ → ℕ × ℕ → ℂ` | μ, U, PL, FPrime |
| 32 | `ramp` | `ℕ → ℤ → ℝ` | — |
| 33 | `symmetric` | `ℕ → ℕ → ℕ → ℕ → ℝ` | u, ramp |
| 34 | `countMain` | `ℕ → ℕ → ℕ → ℕ → ℝ` | u |
| 35 | `integral` | `ℕ → ℕ → ℕ → ℕ → ℂ` | E, wideArcs, geo, symmetric, countMain |
| 36 | `lowExteriorWindow` | `ℕ → ℕ → ℕ → ℂ` | E, wideArcs, geo, symmetric |
| 37 | `inverseRamp` | `ℕ → ℕ → ℕ → ℝ` | u, ramp |
| 38 | `expandedCap` | `ℕ → ℕ` | — |
| 39 | `productCap` | `ℕ → ℕ` | — |
| 40 | `originalInside` | `ℕ → ℕ → ℕ → Prop` | stepCap, u, productCap |
| 41 | `moved` | `ℕ → ℕ → ℕ → Prop` | u |
| 42 | `extended` | `ℕ → ℕ` | — |
| 43 | `modulusLow` | `ℕ → ℕ` | — |
| 44 | `modulusMiddle` | `ℕ → ℕ` | — |
| 45 | `modulusWider` | `ℕ → ℕ` | — |
| 46 | `widerProduct` | `ℕ → ℕ` | — |
| 47 | `belowTarget` | `ℕ → ℕ → Prop` | — |
| 48 | `between` | `(ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ → Prop` | u, extended, widerProduct |
| 49 | `largeSquares` | `ℕ → Finset ℕ` | — |
| 50 | `squareFree` | `ℕ → ℕ → Prop` | largeSquares |
| 51 | `keepLow` | `ℕ → ℕ → ℕ → Prop` | u, moved, modulusLow, modulusMiddle, modulusWider, belowTarget, between |
| 52 | `keepHigh` | `ℕ → ℕ → ℕ → Prop` | u, moved, modulusLow, modulusMiddle, modulusWider, belowTarget, between |
| 53 | `keepSquare` | `(ℕ → ℕ → ℕ → Prop) → ℕ → ℕ → ℕ → Prop` | u, squareFree |
| 54 | `inside` | `(ℕ → ℕ → ℕ → Prop) → ℕ → ℕ → ℕ → Prop` | u, originalInside |
| 55 | `insideDecision` | `(keep : ℕ → ℕ → ℕ → Prop) → (n u v : ℕ) → Decidable (B13.originalInside n u v ∧ keep n u v)` | u, originalInside |
| 56 | `outside` | `ℕ → ℕ → ℕ → Prop` | stepCap, u, expandedCap |
| 57 | `longLow` | `ℕ → Finset ((_ : ℕ) × ℕ)` | stepCap, vl, Y |
| 58 | `keepLowSquare` | `ℕ → ℕ → ℕ → Prop` | u, squareFree, keepLow |
| 59 | `narrowProduct` | `ℕ → ℕ` | — |
| 60 | `near` | `ℕ → ℕ × ℕ → ℕ → Prop` | u, extended, modulusWider, narrowProduct |
| 61 | `lowKept` | `ℕ → ℕ → ℕ → Prop` | expandedCap, originalInside, squareFree, keepLow |
| 62 | `insideLow` | `ℕ → ℂ` | Λ, μ, u, vl, X, w, symmetric, inverseRamp, longLow, near, lowKept |
| 63 | `longHigh` | `ℕ → Finset ((_ : ℕ) × ℕ × ℕ)` | stepCap, vh, Z |
| 64 | `insideHigh` | `ℕ → ℂ` | μ, PR, K, FPrime, u, vh, X, w, symmetric, expandedCap, keepHigh, keepSquare, inside, insideDecision, longHigh |
| 65 | `targetCut` | `ℕ → ℕ` | — |
| 66 | `clipTarget` | `?` | targetCut |
| 67 | `clipSquare` | `?` | squareFree |
| 68 | `outsideLow` | `ℕ → ℂ` | Λ, μ, stepCap, u, vl, X, w, lowExteriorWindow, expandedCap, longLow, targetCut, clipTarget, clipSquare |
| 69 | `outsideHigh` | `ℕ → ℂ` | μ, PR, K, FPrime, u, vh, X, w, integral, outside, longHigh, clipTarget, clipSquare |
| 70 | `reverseExtra` | `ℕ → ℕ → ℕ → ℕ → Prop` | extended, modulusWider, narrowProduct |
| 71 | `reverseCorrection` | `ℕ → ℂ` | Λ, μ, u, vl, X, w, inverseRamp, longLow, lowKept, reverseExtra |
| 72 | `edge` | `ℕ → ℕ` | — |
| 73 | `C` | `ℕ → ℕ → ℕ → ℕ` | edge |
| 74 | `diagonal` | `ℕ → ℕ → ℕ → Prop` | — |
| 75 | `farCount` | `ℕ → ℂ` | Λ, μ, u, vl, X, w, longLow, narrowProduct, lowKept, C, diagonal |
| 76 | `residual` | `ℕ → ℂ` | insideHigh, outsideLow, outsideHigh, farCount |
| 77 | `energy` | `ℕ → ℝ` | residual |
| 78 | `mean` | `ℕ → ℕ → ℝ` | H, energy |

## 3. 目标

```lean
residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)
energy n   = (‖residual n‖ / n)^2
mean n H   = (∑ j ∈ range (H+1), energy (n+2*j)) / (H+1)
target     : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → energy n ≤ mean n n.sqrt + e
```

## 4. 子目标

| 子目标 | 内容 | 状态 |
|--------|------|------|
| S0 | 定义与目标形式化（78 defs + target） | 已完成（编译通过） |
| S1 | `residual` 加法拆分恒等式 | 可做（rfl/unfold） |
| S2 | 三角不等式把 ‖residual‖ 拆成四分量之和 | 可做（norm_add_le） |
| S3a | `farCount`（远端互素对 − gcd·n/(gh) 主项，含 C/diagonal/217-512 分界） | 研究级 |
| S3b | `insideHigh`（高侧 τ₃ 双线性型） | 研究级 |
| S3c | `outsideLow`/`outsideHigh`（补弧/深弧积分：Jdeep、integral、lowExteriorWindow、inverseRamp、reverseCorrection） | 研究级 |
| S4 | 由分量界推出能量 ≤ 窗口均值 | 研究级 |

## 5. 关键子结构

- 主弧 `wideArcs n`：`Q = (log₂(n+2))²`、`Q₁ = ⌊n^(1/3)⌋`、`H = 256·Q₁·Q`，`|t − a/q| ≤ H n/(q·n)`。
- Vaughan：`τ₁`/`τ₃` 双线性型 + `Jdeep`；`Λ` = von Mangoldt，`μ` = Möbius（实数化）。
- 点集与参数：`X n : Finset (ℕ×ℕ)`、`Y n`、`Z n`，配 `u`/`vl`/`vh`，`clipTarget`/`clipSquare` 截断，`w` 权重，`geo`、`ramp`/`inverseRamp`，`lowExteriorWindow`，`integral n u v K`。
- 计数：`symmetric`、`countMain`、`C n g h`（`edge = ⌊n^(63/64)⌋` 以上可除对数）、`diagonal`（|g−h| ≤ n^(2/5)）、`farCount` 的 n^(217/512) 分界。
- 反演修正：`reverseExtra`/`reverseCorrection`（`g ≤ h`、`g·h ≤ narrowProduct`、`q > n^(1/24)`）。

## 6. 未被 target 引用的定义

依赖图上没有入边（定义出来但 `residual`/`energy`/`mean`/`target` 均未引用）的定义：**`τ₁`, `τ₃`, `Jdeep`, `keepLowSquare`, `insideLow`, `reverseCorrection`, `mean`**。

这很关键：`insideLow` 与 `reverseCorrection`（以及只被它们引用的 `near`/`lowKept`/`inverseRamp`/`longLow` 部分）**不参与最终结论**，`residual` 只需 `farCount + insideHigh + outsideLow + outsideHigh`。也就是说冻结语句比“四个 low/high 分量全算”的完整版略弱一点——长期路线可以先把 `insideLow`/`reverseCorrection` 整块搁置。

## 7. 已验证的分解引理（`artifacts/B13Lemmas.lean`，`lake env lean` exit=0，81 s）

- `B13.residual_def : residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)`（S1）
- `B13.norm_residual_le : ‖residual n‖ ≤ ‖farCount n‖ + ‖insideHigh n‖ + ‖outsideLow n‖ + ‖outsideHigh n‖`（S2）
- `B13.norm_residual_le_of_component_bounds`：四分量各自有界 ⇒ 残差有界（S3 的形式化接口）
- `B13.energy_le_of_norm_le : ‖residual n‖ ≤ B → energy n ≤ (B/n)^2`
- `B13.energy_nonneg`、`B13.mean_nonneg`、`B13.mean_zero : mean n 0 = energy n`、`energy_def`、`mean_def`

## 8. 结论

这是二维 Vaughan/Type-II 分解的定量误差控制陈述；S3/S4 为研究级（相当于论文主定理）。本轮把 10,611 字符的不可读冻结语句变成 78 个可单独引用定义 + 可陈述子目标；后续按 S1→S2→S3→S4 增量推进，每步独立可编译。


## 9. 目标归约（已用 Lean 验证）

`artifacts/B13Goals.lean`（`lake build Conjectures.Goldbach.B13Goals` exit=0，147.8 s）证明：

- `B13.target_of_residual_sublinear : (∀ e > 0, ∃ N, ∀ n ≥ N, ‖residual n‖ < e·n) → target`
- `B13.residual_sublinear_of_components`：四个分量各自 `o(n)` ⇒ 残差 `o(n)`
- `B13.target_of_component_sublinear`：四个分量各自 `o(n)` ⇒ 冻结目标 `target`

推理链条（关键一步是已有 `mean_nonneg`）：`mean n n.sqrt ≥ 0`，所以只要 `energy n → 0`（即 `‖residual n‖ = o(n)`，取代入 e:=√e 的次线性界），就有对足够大的 n：

```lean
energy n = (‖residual n‖/n)^2 < (√e)^2 = e ≤ mean n n.sqrt + e
```

**因此冻结目标不再需要“窗口平均化”论证**：它被严格归约为四个分量的逐点次线性估计。

## 10. 活跃核心

`target` 的传递闭包（`residual`/`energy`/`mean` 所需定义）共 **67 / 78** 个；未被引用的 **11** 个是：`S`, `B₃`, `τ₁`, `τ₃`, `Jdeep`, `inverseRamp`, `keepLowSquare`, `near`, `insideLow`, `reverseExtra`, `reverseCorrection`。

各分量的闭包规模：`farCount` 36、`insideHigh` 39、`outsideLow` 32、`outsideHigh` 37。注意 `τ₁`、`τ₃`、`Jdeep`、`insideLow`、`reverseCorrection` 全部落在未引用集合里——冻结语句实际**不含** Vaughan 双线性项与 low 侧内部项。

## 11. 剩余子目标（S3a–d，精确形式）

全部写成一阶形式（`B13Goals.lean` 里的假设形式）：

| 子目标 | Lean 形式 | 数学内容 |
|--------|-----------|----------|
| S3a | `∀ e>0, ∃N, ∀n≥N, ‖farCount n‖ < e*n` | 远端互素对数 `C n g h` 与主项 `gcd(g,h)·n/(gh)` 的计数误差（Type-I/除数问题，含 `edge=⌊n^(63/64)⌋`、`diagonal`、`n^(217/512)` 分界） |
| S3b | `∀ e>0, ∃N, ∀n≥N, ‖insideHigh n‖ < e*n` | 高侧内部区 `∑_{i,j} w·μ·FPrime·integral` 的双线性指数和估计（Type-II） |
| S3c | `∀ e>0, ∃N, ∀n≥N, ‖outsideLow n‖ < e*n` | 低侧补弧 `lowExteriorWindow` 上的贡献（大筛/分部积分，指数窗口 `stepCap`/`targetCut`/`expandedCap`） |
| S3d | `∀ e>0, ∃N, ∀n≥N, ‖outsideHigh n‖ < e*n` | 高侧补弧 `integral`+`outside` 条件上的贡献 |

四条都是论文级估计（相当于 Type I/II 误差项的 `o(n)` 控制），是本任务长期工作的主体；S1/S2/S4 已完成，接口已用 Lean 固定。


## 12. S3a 计数核心（已用 Lean 证明）

`artifacts/B13Count.lean`（`lake env lean` exit=0，51.7 s，`namespace B13Count`）证明：

- `lcm_dvd_sub`：若 `t₁ < t₂` 都满足 `g ∣ t`、`h ∣ n - t` 且 `t₂ ≤ n`，则 `lcm g h ∣ t₂ - t₁`。
- `divSet n g h = {t ∈ [1, n-1] : g ∣ t ∧ h ∣ n - t}`（`mem_divSet` 特征化）。
- `gap_divSet`：`divSet` 的元素两两间隔至少 `lcm g h`（间隔引理）。
- `card_divSet_le : (divSet n g h).card ≤ n / lcm g h + 1`（`hg, hh > 0`）。

这给出 `farCount` 中 `C n g h` 的上界：statement 里的 `C` 只是 `divSet` 再加 `edge n < t`、`edge n < n - t` 两个过滤条件，因此

```
C n g h ≤ (divSet n g h).card ≤ n / lcm g h + 1 = gcd(g,h)·n/(g·h) + 1
```

也就是说 `farCount` 里的 `C n g h - gcd·n/(gh)` 逐点 ≤ 1（上侧）。这正是主项与真实计数之间的组合误差；S3a 剩下的部分是把 `∑ w·μ·Λ·(C − 主项)` 的权重和估到 `o(n)`。

下界（`C ≥ n/lcm − O(1)`）需要中国剩余定理构造解，是 S3a 的下一步。

## 13. S3a 点态上界（已 Lean 验证）

`artifacts/B13CountApply.lean`（import B13Defs + B13Count，`lake build` exit=0，102.5 s）：

- `B13.C_subset_divSet : C n g h ⊆ B13Count.divSet n g h`（语句的 `C` 带 `edge n` 截断，是纯同余点集的子集）
- `B13.C_le : C n g h ≤ n / Nat.lcm g h + 1`（对 `0 < g, h`）
- `B13.gcd_mul_lcm_cast : (gcd:ℝ)*(lcm:ℝ) = (g:ℝ)*(h:ℝ)`
- `B13.gcd_mul_div_eq : (gcd:ℝ)*n/((g:ℝ)*(h:ℝ)) = (n:ℝ)/(Nat.lcm g h:ℝ)`
- `B13.C_sub_main_le_one : (C n g h : ℝ) − (gcd:ℝ)*n/((g:ℝ)*(h:ℝ)) ≤ 1`

即冻结语句 `farCount` 中每一项 `C n g h − gcd·n/(gh)` 的**上界为 1**（不是 o(n)）。
下界 `C ≥ n/lcm − O(1)`（CRT 构造）尚未完成。

### 13.1 farCount 的确切形式（B13Defs.lean:164）

```
farCount n = ∑ i ∈ X n, ∑ j ∈ longLow n,
  if lowKept ∧ gcd(g,h) ∣ n ∧ ¬(g*h ≤ narrowProduct) then
    (if diagonal then 0
     else if g ≤ n^(217/512) then 0
          else (C n g h : ℂ) - (gcd(g,h)*n/(g*h) : ℂ))
  else 0
```

即 `farCount` 的被加项**恰好**是 `C n g h − gcd·n/(g·h)`，而 §13 的
`C_sub_main_le_one` 给出 `(C − gcd·n/(gh) : ℝ) ≤ 1`；又 `gcd·n/(gh) ≥ 0`，
故被加项实部有上界 1、下界 `−gcd·n/(gh)`。上界 1 是 `O(1)` 而非 `o(n)`，
所以 `farCount` 的 o(n) 估计需要把这些 O(1) 项求和后**按权重相消**——这是
`farCount` 部分真正的分析内容（不是计数问题）。CRT 下界 `C ≥ n/lcm − O(1)`
对当前上界估计不是必需，保留为 WIP（`B13_COUNT_LOWER_WIP.lean`，未编译通过）。

## 14. 分量范数上界（已 Lean 验证）

`artifacts/B13SizeBounds.lean`（import B13Defs，`lake build` exit=0，102.7 s）：

- `B13.norm_ite_zero_le {p} (d : Decidable p) (a : ℂ) : ‖@ite ℂ p d a 0‖ ≤ ‖a‖`
- `B13.norm_insideHigh_le n : ‖insideHigh n‖ ≤ Σ_{i∈(X n).filter (u i ≤ expandedCap n)} Σ_{j∈(longHigh n).filter (vh j ≤ expandedCap n)}
  ‖w n i‖ * (|μ j.1| * ‖FPrime (PR n) j.2.2‖) * ‖symmetric n (u i) (vh j) (K n / j.2.2)‖`
- `B13.norm_outsideHigh_le n`：同样的双和形式，最内层换 `‖integral n (u i) (vh j) (K n / j.2.2)‖`

这些是“三角不等式层”，给出各分量的**规模**上界，但不含任何相消。后续需要：
(1) 估计 `symmetric`/`integral` 这类核的量级（Fejér 型，通常 ≤ 1 或 ≤ log 因子）；
(2) 估计求和指标集 `X n`、`longHigh n`、`longLow n` 的基数；
(3) 真正的解析相消（Vaughan/Type-II），这才是 o(n) 的来源。

## 15. 核函数量级（已 Lean 验证）

`artifacts/B13Kernel.lean`（`lake build` exit=0，144.8 s）：
- `B13.norm_E (x : ℝ) : ‖E x‖ = 1`（`E x = exp(2πix·I)`）
- `B13.norm_geo_le (g a b t) : ‖geo g a b t‖ ≤ #(Ioc a b)`

`artifacts/B13Kernel2.lean`（exit=0，139.7 s）：
- `B13.abs_ramp_le_half (m r) : |ramp m r| ≤ 1/2`
- `B13.abs_add_ramp_le : |a| ≤ 1/2 → |b| ≤ 1/2 → |a+b| ≤ 1`
- `B13.abs_symmetric_le (n u v p) : |symmetric n u v p| ≤ 1`

其中 `ramp m r = (m-1)/(2m) - (r mod m)/m`，`symmetric = ramp h (...) + ramp g (...)`
（当 `gcd(u,v) ∣ n ∧ v*p < n`，否则 0）。这给出平滑因子的一致有界性：
`symmetric` 这一项对 `‖residual‖` 的贡献至多 1 倍权重。

`docs/B13_SCALE_WIP.lean` 记录指标集基数界（`#(X n) ≤ (B₁ n+1)(n+1)` 等）尝试，
因 `Finset.mem_Ioc` 细节暂未编译通过，保留为 WIP。

## §17 B13Scale2 通过（2026-12-02 12:17）

- rtifacts/B13Scale2.lean：B13.card_Y_le (n) : #(Y n) ≤ (K n + 1) * (U n + 1)、B13.card_Z_le (n) : #(Z n) ≤ (U n + 1) * ((split n + 1) * (n + 1))。
- 坑：Finset.sum_const + 
smul_eq_mul 后目标里出现 ↑(#s) * b = #s * b（Nat→Nat 的 Nat.cast 未被消去），补 Nat.cast_id 即通过。两处都是这个修法。
- 验证：lake build Conjectures.Goldbach.B13Scale2 → exit=0，18255 jobs，"Build completed successfully"（12:17，35 s 重放）。
- 至此 b13 侧共 **15 个 kernel 通过的模块**；池中 b13 仍是唯一在手的租约（357 分、4 claims）。
