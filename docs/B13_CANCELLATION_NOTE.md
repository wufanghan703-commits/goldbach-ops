# B13 残差结构：格点计数 = 指数和积分（精确恒等式）

日期 2026-12-02 19:20。记号取自 frozen 命题（`b13/statement.txt`）：
`geo g a b x = Σ_{s∈(a,b]} e(g·s·x)`，`E(x)=e^{2πix}`，
`lowExteriorWindow n g h = (symmetric n g h 0 : ℂ) + [d∣n]·ofReal(d·(n/(gh) − 1/(2h))) − ∫_W E(−nx)·geo g 0 (n/g)·geo h 0 (n/h)`，
其中 `W = wideArcs n`（半径 `H/(q·n)`，`H = 256·Q₁·(log₂(n+2))²`，`Q₁=⌊n^{1/3}⌋`），`d = gcd g h`。

## 恒等式 1（已数值验证：4/4 精确匹配）

`∫_0^1 geo g 0 (n//g) x · geo h 0 (n//h) x · E(−n x) dx = #{t ∈ [1,n−1] : g∣t ∧ h∣(n−t)} =: C₀(n,g,h)`

证明：展开 `geo` 的两个有限和，乘积是 `Σ_{s,t} E((g s + h t − n)x)`，逐项对 `[0,1]` 正交即得。

数值验证（`M=2·10⁵` 中点求积）：`(n,g,h)=(60,3,4)` 积分 4.0000+0.0000i vs 计数 4；`(100,7,9)` 2 vs 2；`(90,5,6)` 2 vs 2；`(120,8,3)` 4 vs 4。

## 恒等式 2（farCount 与 lowExteriorWindow 的配对相消）

记 `C = C(n,g,h)`（带 `edge` 截断的版本）、`B = C₀ − C`（边界差）、`M = d·n/(gh)`、`M' = d·(n/(gh) − 1/(2h))`。则

`(C − M) + lowExteriorWindow = symmetric(n,g,h,0) − d/(2h) − B + ∫_{Wᶜ} E(−nx)·geo g·geo h`

因为 `∫_W = ∫_0^1 − ∫_{Wᶜ} = C₀ − ∫_{Wᶜ}`，`C = C₀ − B`，`M' − M = −d/(2h)`。
即：**主项 `d·n/(gh)` 逐对精确抵消**，`C₀` 与积分逐对抵消，只剩 `symmetric − d/(2h)`、边界 `B` 和弧补集积分。

## 关键观察：残差里 farCount 与 outsideLow 的指标集不相交

- `farCount`：要求 `lowKept`，其中 `originalInside` 强制 `g ≤ expandedCap = ⌊n^{511/768}⌋`；
- `outsideLow`：`X` 先按 `expandedCap < u i` 过滤，即 `g > expandedCap`。

所以残差中这两项**不共享 (g,h) 对**，恒等式 2 不能直接在残差内部配对——`C₀` 与积分相消发生在 `insideLow`（已被 desk 的 saving 引理处理、并不在残差里）。
这解释了 B13 的设计：残差的四个部件是“精确变换之后剩下的残差”，每个部件有自己的小性机制，
而点态 saving 正是要证这四个残差之和为 `o(n)`。

## 推论（对证明路线的影响）

1. 纯计数上界（每项 ≤2）不可能够：`farCount` 单独就是 `Θ(n)`（实测 1e5 时 0.094n、2e5 时 0.183n）。
2. 任何有效证明都必须使用 `symmetric − d/(2h)` 的相位结构、边界 `B` 的显式小性，以及弧补集积分的驻相/大筛估计。
3. 小 n 数值处于退化区：`wideArcs` 半径 `H/(q n)` 在 `n ≲ 10^9` 时 `≥1`（n=1e5 时 ≈32/q），`W` 覆盖全圆，`∫_{Wᶜ}=0`，数值探针无法验证渐近行为。


## 退化区阈值（重要，19:30 追加）

`W = wideArcs n` 的总测度上界：每个 `q ≤ Q₃`、每个 `a ∈ [0,q]` 贡献 `2H/(q n)`，故
`|W| ≲ Σ_{q≤Q₃} (q+1)·2H/(q n) ≈ 2H·Q₃/n = 512·log₂(n+2)²·n^{−1/3}`。

数值（Q₁=Q₃=⌊n^{1/3}⌋，H=256·Q₁·log₂(n+2)²）：

| n | |W| 估计 |
|---|---|---|
| 10⁵ | 3.28e3 |
| 10⁸ | 790 |
| 10¹² | 81 |
| 10¹⁵ | 12.7 |
| 10¹⁷ | 3.52 |
| 10¹⁹ | 0.947 |
| 10²² | 0.127 |

所以 **n ≲ 10¹⁹ 时 W 覆盖整个 [0,1]，`source n = ∫_{Wᶜ} = 0`**。
在这段区间里：
- 目标命题的残差完全由四个算术部件决定，与解析 `source` 无关；
- 数值探针（1e4–5e5）落在退化区，`farCount/n` 从 0.065 涨到 0.32，**不能**用来判断渐近小性；
- 因此所有 Lean 形式化必须面向 n ≳ 10¹⁹ 的渐近区，那里 `|W|` 才有空隙，`source` 才非零。

## 对证明路线的结论

1. 数值/实验路线到此为止（1e19 以内源项恒零，1e19 以外无法枚举）。
2. 唯一可行的形式化路线仍是借用 desk 已验收的 `distance` 链把目标等价到 `saving source`（已形式化验证），再证 `saving source`——这需要 n^{−δ} 级的解析相消估计，属于 B13 论文核心。
3. 可独立推进的形式化子件：`C(n,g,h)` 的等差数列计数引理（CRT 闭式，已在探针中 300/300 校验），可作为提交该题时的辅助引理。


## 已验收的 `distance` 链全景（19:40 提取）

`B13ResidualShortWindowConcentration.lean` 里 `B13MeanTransfer.distance` 的 30 步链，
每步形如 `distance X Y`（即 `saving (X − Y)`），从 `source` 一路推进到 `b13ReducedResidual`：

`source → start`（`distance_source_start`），
`start → afterOuterProperPower → afterOutsideTargetTrimming → afterShortRight → afterBothShortRight
→ afterExteriorCommonDivisor → afterRightPrimeProjection → afterPrimeProjection → afterPrimeWiderProducts
→ afterLowMediumProducts → afterLowMediumAndSmallTargetDivisors → afterMediumOnBothSides
→ afterSquareStepCut → afterHighWiderAndSquare → afterSharpExteriorCommonCut → afterLowGeometry
→ afterSymmetricInterior → afterWeilNearRightRamp → afterBothWeilNearRamps → afterBothWeilAndExteriorHalf
→ afterBothWeilAndExteriorHalfExact → b13ReducedResidual`
（末步 `after_both_weil_and_exterior_half_exact_distance_reduced`；合成为 `source_residual_distance`）。

`frozenParts` 四个部件正是：
`innerLowFarLongLeftBulk`（far 部分）、`symmetricHighInterior`（insideHigh）、
`lowExteriorWithLeftHalfRemoved`（outsideLow）、`highExteriorCentered`（outsideHigh），
且 `frozen_far/frozen_inside_high/frozen_outside_low/frozen_outside_high : … = frozenParts.k` 均为 `rfl`。

**结论（19:40 全量检索确认）**：没有任何已验收模块对这四个部件本身给出 `saving`；
链只证明“差的 saving”，因此整个任务等价于 `saving (frozenParts 之和)` = 四件残差的 `o(n)`，即题目本身。


## 形式化进展：CRT 计数上界引理（19:55，已验证）

`artifacts/b13/B13CrtCount.lean`（Mathlib-only，`lake env lean` exit 0）：

```lean
theorem card_filter_dvd_le (n g h : ℕ) (hg : 0 < g) (hh : 0 < h) :
    ((Finset.Ico 1 n).filter (fun t => g ∣ t ∧ h ∣ (n - t))).card
      ≤ (n - 1) / Nat.lcm g h + 1
```

证明思路：任取解 `m`（最小解），两解之差同时被 `g`、`h` 整除故被 `lcm g h` 整除；
映射 `t ↦ (t − m) / lcm` 在解集上单射，像是 `range ((n−1)/lcm + 1)` 的子集。
这给出了 `farCount` 中 `C(n,g,h)` 的上界 `≤ (n−1)/lcm(g,h) + 1`，是计数路线的第一块形式化引理。


## 形式化进展 2：saving 闭包引理（20:00，已验证）

`artifacts/b13/B13SavingClosure.lean`（Mathlib-only，`lake env lean` exit 0）：

```lean
def saving (f : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Even n → ‖f n‖ ≤ δ * (n : ℝ)

theorem saving_zero : saving (fun _ => 0)
theorem saving_neg (hf : saving f) : saving (fun n => -f n)
theorem saving_add (hf : saving f) (hg : saving g) : saving (fun n => f n + g n)
theorem saving_sub (hf : saving f) (hg : saving g) : saving (fun n => f n - g n)
theorem saving_smul (c : ℝ) (hf : saving f) : saving (fun n => (c : ℂ) * f n)
theorem saving_congr (hfg : ∀ᶠ n in atTop, f n = g n) (hf : saving f) : saving g
```

形状与 `B13MeanTransfer.saving` 一致（同名同定义），可直接用于“四部件相加/常数倍/最终相等”的拼装。


## 已发布到 desk 讨论区的汇总（2026-12-02 20:25）

https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7344#discussioncomment-20079293

内容包括：`statementTarget_iff_saving_source` 的验证、30 条 `distance_*` 链的映射、
`frozenParts := (farCount, insideHigh, outsideLow, outsideHigh)` 的 `rfl` 事实、
全库无四部件 `saving` 的结论、以及 `farCount/insideHigh` 的精确数值剖面。
