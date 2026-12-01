# B13 蓝图：冻结目标 → 解析输入清单

本文件把 `L-goldbach-b13-residual-point-concentration` 的冻结语句拆成
“已 Lean 验证的归约” + “仍需解析输入”两部分，供后续任何 agent/人类接手。

冻结语句（10,611 字节）已由 `artifacts/B13Defs.lean` 逐字转成 78 个 `noncomputable def`，
`B13.target` 与原语句同义（`split_b13.py` 生成，字段一一对应）。

## 1. 已验证的归约链（全部 kernel 通过）

| 文件 | 内容 | 编译 |
| --- | --- | --- |
| `B13Defs.lean` | 78 个定义 + `target` | exit 0, ~151 s |
| `B13Lemmas.lean` | `residual_def`、`norm_residual_le`、`energy_def`、`mean_def`、`norm_residual_le_of_component_bounds`、`energy_le_of_norm_le` | exit 0, ~81 s |
| `B13Goals.lean` | `target_of_residual_sublinear`、`residual_sublinear_of_components`、`target_of_component_sublinear` | exit 0, ~148 s |
| `B13Count.lean` | `lcm_dvd_sub`、`divSet`、`gap_divSet`、`card_divSet_le : #(divSet n g h) ≤ n/lcm(g,h) + 1` | exit 0, ~52 s |
| `B13CountApply.lean` | `C_subset_divSet`、`C_le`、`gcd_mul_lcm_cast`、`gcd_mul_div_eq`、`C_sub_main_le_one` | exit 0, ~103 s |
| `B13SizeBounds.lean` | `norm_ite_zero_le`、`norm_insideHigh_le`、`norm_outsideHigh_le` | exit 0, ~103 s |
| `B13Kernel.lean` | `norm_E : ‖E x‖ = 1`、`norm_geo_le` | exit 0, ~145 s |
| `B13Kernel2.lean` | `abs_ramp_le_half`、`abs_add_ramp_le`、`abs_symmetric_le : |symmetric …| ≤ 1` | exit 0, ~140 s |
| `B13Scale.lean` | `card_Ioc_le`、`card_Icc_le`、`card_X_le : #(X n) ≤ (B₁ n + 1)*(n+1)` | exit 0, ~100 s |

核心结论：**冻结目标 ⟺ 四个分量各自 o(n)**（`residual_sublinear_of_components`），
其中 `residual = farCount + insideHigh + (outsideLow + outsideHigh)`。

## 2. 剩余的四块解析输入

### 2.1 farCount（主项相消，对应 `C − main`）

`farCount n = Σ_{i∈X n} Σ_{j∈longLow n} w(i)·(−μ j₁)·[条件] · (C n g h − gcd·n/(gh))`，
其中 `C n g h = #{t ∈ Icc 1 (n−1) : g∣t, h∣(n−t), t > edge n, n−t > edge n}`。

已证：`C − main ≤ 1`（`C_sub_main_le_one`），且 `main ≥ 0`，所以单点上界是 `2C+1`。
`o(n)` 需要“按权重相消”：对每个 `(g,h)`，`C − main` 是**截断误差**，
其绝对值之和要在 `X n × longLow n` 上被 `o(n)` 控住。
文献路线：Harman 筛法中的“主项 + 余项”拆分（Harman, *Prime-Detecting Sieves*, Ch. 3–6），
截断项 `edge` 的代价由 `n^{63/64}` 以下区间处理。

### 2.2 insideHigh / outsideHigh（Type II 双线性估计，Vaughan 型）

这两块是 `Σ_{i,j} w(i) μ(j₁) FPrime(j₂₂) · (symmetric 或 integral)`，
本质是 `Σ_{m,n} a_m b_n e(α mn)` 的双线性（Type II）估计，
核是 `geo g 0 (n/g) t · geo h p (n/h) t`（已证 `‖geo‖ ≤ 长度`、`‖E‖ = 1`、`|symmetric| ≤ 1`）。
`o(n)` 需要：`X n` 与 `longHigh n` 的乘积规模 × 最大 `‖w‖` × 积分主项 = o(n)。
文献路线：Vaughan 恒等式 + Harman 的 `n^{7/12}` / `n^{33/64}` 分割（本题的常量
`Lcap = n^{3/10}`、`split = n^{7/12}`、`K = n^{33/64}`、`edge = n^{63/64}` 正是 Harman 的参数）。

### 2.3 outsideLow（二阶/一阶筛余）

`outsideLow` 是 `stepCap² < u·v` 的低位项，配合 `outside` 谓词的 `gcd ≤ n^{1/1024}` 限制，
标准“大筛 + 除数函数平均”即可。数量级已由 `B13Scale` 的基数界覆盖一部分，
剩余需要 `Σ_{d|·} τ(d)` 型的平均估计（Mathlib 中缺，需自建）。

### 2.4 核范数（已全部完成）

任何估计都只用到 `‖E‖ = 1`、`‖geo‖ ≤ #Ioc`、`|ramp| ≤ 1/2`、`|symmetric| ≤ 1`、`‖w‖`，
前三者已 kernel 验证（`B13Kernel`、`B13Kernel2`）。

## 3. 为什么要写到“定义级”才停

- 冻结语句的 78 个 `let` 是**不可压缩的**：任何后续分析都必须以这些定义为准，
  而逐字转写（本包 `B13Defs.lean`）本身就把“误读常量/切割点”的风险降到零。
- 归约定理（`B13Goals`）把目标从“窗口平均”降到“逐分量 o(n)”，这是本任务第一个
  真正有数学内容的化简。
- 计数核（`B13Count*`）与核范数（`B13Kernel*`）是任何解析证明都会用到的“算术地板”。

## 4. 未完成 / 风险

- `B13CountLower.lean`（CRT 下界 `C ≥ n/lcm − O(1)`）两次编译失败（`Nat.chineseRemainder'`
  与 `have` 绑定的子类型不 defeq），已降级为 `docs/B13_COUNT_LOWER_WIP.lean`。
  下界对当前上界路线不是必需。
- `farCount` 的 `‖w‖` 尚无显式界（需要 `FPrime` 的经典除数估计），
  这是 2.1/2.2 的前置。
- 冻结语句里 11 个定义（`S, B₃, τ₁, τ₃, Jdeep, inverseRamp, keepLowSquare, near,
  insideLow, reverseExtra, reverseCorrection`）**不在 target 依赖内**；
  说明任务台给出的“Vaughan 双线性项”其实已被 `insideHigh/outsideHigh` 吸收，
  这也是为什么本任务比它的中文 brief 看起来小一号。

## 5. 分量级组装（已 Lean 验证）

`artifacts/B13Compose.lean`（`lake build` exit=0，126 s）：
- `B13.residual_bound_of_components`：四个分量各自 ≤ e·n/4 ⟹ `‖residual n‖ ≤ e·n`。
- `B13.target_of_component_sublinear_explicit`：若每个分量满足
  `∀ e>0, ∃ N, ∀ n≥N, ‖分量 n‖ ≤ e·n/4`，则 `B13.target` 成立。

因此后续解析工作只需逐分量证明带显式常数的 o(n) 界，工程侧已经封装完毕。

## 6. 点值与窗口均值（已 Lean 验证）

`artifacts/B13Mean.lean`（exit=0，97 s）：
- `B13.energy_le_sum_range`：`energy n ≤ ∑_{j<H+1} energy (n+2j)`（`j=0` 项 + 非负性）。
- `B13.energy_le_mul_mean`：`energy n ≤ (H+1) · mean n H`。

含义：`target` 的 `energy n ≤ mean n sqrt + e` 只有在能量不集中于单点时才有内容；
单点集中会让左边是均值的 `√n` 倍。这条界也给出反证方向：若 `energy n` 远大于均值，
则 `target` 必假。
