# b13 点态界：到“单一不等式”的最终归约

日期：2026-12-02 20:40。目标：`L-goldbach-b13-residual-point-concentration`（459 分，租约在手）。

## 已验证的归约链

1. `Conjectures.Goldbach.B13StatementBridge`（kernel 验证，`lake env lean` exit 0）：
   - `B13Bridge.statementTarget` 是题目 statement 的逐字重放（88 个 `let`）；
   - `statementTarget_iff_pointConc : statementTarget ↔ GoldbachB13Reduction.PointConc B13WindowDelivery.frozenResidual`；
   - `statementTarget_iff_saving_source : statementTarget ↔ B13MeanTransfer.saving B13EarlyTransfer.source`；
   - `statementTarget_of_saving : Saving frozenResidual → statementTarget`（kernel 验证，无需任何均值输入）；
   - `statementTarget_of_saving_source : B13MeanTransfer.saving source → statementTarget`（同样已验证）。
2. `B13PointTaskReal`：`task_iff_saving_source`（用已验收的 `short_window` + `dyadic` + `frozen_distance`）。
3. 因此本题**当且仅当**需要：
   ```lean
   theorem frozenResidual_saving :
       GoldbachB13Reduction.Saving B13WindowDelivery.frozenResidual
   ```
   即 `‖frozenResidual n‖ ≤ δ·n` 对任意 δ>0、充分大的偶数 n 成立；
   `frozenResidual = ((farCount + insideHigh) + (outsideLow + outsideHigh))`。

## 为什么现有材料不够

- 已验收的 10 个 B13 模块给出的都是**差是 saving**（`distance` 链，30 步）或**均值**（`short_window`、`dyadic`）：
  `distance source frozenResidual`，`mean(n,√n) ≤ mean(n,n)+ε`，`mean(n,n) ≤ ε`。
- 全库 grep：四个部件（`farCount/insideHigh/outsideLow/outsideHigh`）没有任何 `saving` 引理。
- 组合恒等式（`inner_low_far_bulk_eq_long_add_short`、`inner_low_near_and_half_endpoints_saving` 等）只把
  `afterBothWeilAndExteriorHalfExact` 与 `residual` 互相插值，等价关系仍然停在 `saving source ⟺ saving residual`。

## 缺的估计（论文级）

`farCount` 主导：`farCount n = Σ_{(i,j)∈X×longLow} w_i·(−μ_j)·Λ_j·1{diagonal}·(C(n,g,h) − d·n/(gh))`，
其中 `|C − d·n/(gh)| ≤ 1 + n/lcm(g,h)`；|X|·|longLow| ≈ n^{1.24}（精确计数见 `B13_CANCELLATION_NOTE.md`）。
即使逐项用 trivial 界也只能得到 `O(n^{1.24+o(1)})`，要拿到 `o(n)` 必须利用 `C − d·n/(gh)` 在
`(i,j)` 上的**跨对相消/等分布**（这正是 B13 论文的核心），不是计数或初等估计能达到的。
desk 自己的 `saving_of_expanded_volume_bound` 也要求形如 `‖f n‖ ≤ K·n^{767/768}·T^7·log^7` 的
幂节省界（1/768 的节省来自除数结构），目前无人给出 `frozenResidual` 的此类界。

## 可提交的判定标准

只要出现下面任意一项，本题即可一步组装提交：
- 某个新验收模块给出 `Saving frozenResidual`（或四个部件各自的 `Saving`）；
- 某个新验收模块给出 `B13MeanTransfer.saving B13EarlyTransfer.source`；
- 某个新验收模块给出 `‖frozenResidual n‖ ≤ K·n^{767/768}·T^7·log^7`（配合 `saving_of_expanded_volume_bound`）。

## 8. farCount 与已验收模块 volume-gap 引理的结构对比（2026-12-02 21:05 追加）

冻结语句里（`b13/statement.txt`）：

```
farCount n = Σ i ∈ X n, Σ j ∈ longLow n, w n i * (-(μ j.2)) * Λ j.1
  * 1{lowKept n (u i) (vl j) ∧ gcd(u i, vl j) ∣ n ∧ ¬(u i*vl j ≤ narrowProduct n)}
  * (if diagonal n (u i) (vl j) then 0
     else if u i ≤ ⌊n^(217/512)⌋ then 0
     else C n (u i) (vl j) - gcd(u i,vl j)*n/(u i * vl j))
```

已验收模块的 `B13WindowDelivery` 里有同形的“计数−体积”量：`prefixVolumeFamily n I R (fun i => n / leftBilinearStep i) ... gate`，其 saving 由
`far_inner_filtered_wave_eq_thin_add_volume` + `saving_of_expanded_volume_growth` 给出（`‖·‖ ≤ 917524·n^(767/768)·T⁷·logBudget⁷`）。

但两者的**门控条件不同**：

| | 冻结语句 `farCount` | 模块 `farInnerWeightedVolumeGap` |
|---|---|---|
| 频域条件 | `Lcap n < u i`, `u i ≤ n`, `lowKept` | `farInnerFrequencyGate`（`farInnerProductThreshold n < u*v` 且 `gcd ≤ farInnerCommonDivisorBound`）|
| 乘积条件 | `¬(g*h ≤ narrowProduct n)`，`g ≤ ⌊n^(217/512)⌋` 时置 0 | `thin` 阈值 + `highFarStripProductCap` |
| 对角排除 | `diagonal n g h := g ≤ h+⌊n^(2/5)⌋ ∧ h ≤ g+⌊n^(2/5)⌋` | 无同名条件 |

结论：不能把 `farCount` 直接套进模块的 `saving` 引理；若要走这条线，必须对这套门控重证一遍 `saving_of_expanded_volume_growth` 的前提（等价于重做模块里数百行的 volume-gap 估计），工作量与从零做相当。

## 9. 数值现状（2026-12-02 21:05）

- `farCount` 精确值：n=10⁵ → 0.094n；2·10⁵ → 0.183n；5·10⁵ → 0.320n；10⁶ → 0.446n（`pairs` 依次 1.4e8、5.5e8、3.4e9、1.4e8? 以日志为准）。
- `n=10⁷` 探测进行中：`|X|=9,034,741`、`|longLow|=614`、`pairs=5,547,330,974`（纯 Python 逐对，预计约 40 分钟）。
- 解释：四件之间必须大幅相消；残余是否 o(n) 取决于跨 (g,h) 的加权体积差抵消，这正是 desk 未解决的核心。
