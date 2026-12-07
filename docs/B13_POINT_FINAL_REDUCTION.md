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

## 10. 关键结构发现：`C ≡ 0` 直到 n ≈ 2^64（2026-12-02 21:15）

`C n g h` 的定义带 `edge n < t ∧ edge n < n - t`，其中 `edge n = ⌊n^(63/64)⌋`。于是该计数窗口
`(edge, n - edge)` 非空当且仅当 `edge < n/2`，即 `n^(1/64) > 2`，也就是 **n > 2^64 ≈ 1.84·10^19**。

因此在 `n ≤ 2^64` 的整个范围内 `C n g h = 0`，`farCount n = -n · Σ_{gates} w(n,i)·(-μ(j.2))·Λ(j.1)/L(g,h)`，
其大小是 Θ(n)（数值上 10^7 处 = 1.05n，与探测一致）。**所有可计算的 n 都落在这个"平凡区"**：
`energy n` 与 `mean n` 都是 Θ(1)，statement 的 `energy ≤ mean + ε` 在这些 n 上并不提供信息；
真正需要 `o(n)` 的行为从 n ≈ 2^64 之后才开始。

这意味着：
1. 数值探测（n ≤ 10^7 或任何 < 2^64）**无法**判断 statement 的真假，我的 10^6/10^7 数据只反映平凡区；
2. 证明必须在 n > 2^64 的范围内做算术估计：`C n g h ≈ (n - 2·edge n)/L + O(1)`，主项偏差 `-2·edge n/L` 与
   `Σ w·(-μΛ)/L` 型的加权和一起被 `o(n)` 要求吸收——这是 B13 论文的核心估计，不是数值可验证的；
3. desk 把 `edge = n^(63/64)` 这样设置，使得任务在可计算范围内看起来"显然成立/显然不成立"都不成立，任务本身是研究级的。

## 11. 形式化产物：`B13EdgeCutoff.lean`（2026-12-02 21:25，kernel 已验证）

`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens\lean\B13EdgeCutoff.lean`（`lake env lean` exit 0）：

```lean
def edge (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (63 / 64 : ℝ)⌋₊

theorem not_edge_lt_and (n t : ℕ) (hge : n ≤ 2 * edge n) (ht : t ≤ n) :
    ¬ (edge n < t ∧ edge n < n - t)

theorem C_eq_zero_of_two_edge_ge (n g h : ℕ) (hge : n ≤ 2 * edge n) :
    ((Finset.Icc 1 (n - 1)).filter
        (fun t => g ∣ t ∧ h ∣ (n - t) ∧ edge n < t ∧ edge n < n - t)).card = 0
```

即：只要 `n ≤ 2·edge n`（对一切 `n ≤ 2^64` 成立），冻结语句里的 `C` 恒为 0。已发布 `artifacts/b13/B13EdgeCutoff.lean`。

## 12. 形式化产物：`B13CrtResidue.lean`（2026-12-02 21:40，kernel 已验证）

`lake env lean` exit 0（仅一条 unused-variable 警告）：

```lean
theorem lcm_dvd_sub {n g h t₁ t₂} (h12 : t₂ ≤ t₁) (hn : t₁ ≤ n) (hn2 : t₂ ≤ n)
    (hg1 : g ∣ t₁) (hg2 : g ∣ t₂) (hh1 : h ∣ (n - t₁)) (hh2 : h ∣ (n - t₂)) :
    Nat.lcm g h ∣ (t₁ - t₂)

theorem modEq_lcm ... : t₁ ≡ t₂ [MOD Nat.lcm g h]
```

即 `C` 的解集是模 `L = lcm(g,h)` 的一个剩余类——这是 n>2^64 区精确计数恒等式的基础。已发布 `artifacts/b13/B13CrtResidue.lean`。

## 13. `B13SavingAdd.lean`（2026-12-02 21:50，kernel 已验证）

`lake env lean` exit 0（无警告），Mathlib-only，导入 `B13PointReductionAbstract`：

```lean
theorem saving_add {f g} (hf : Saving f) (hg : Saving g) : Saving (f + g)
theorem saving_neg {f} (hf : Saving f) : Saving (-f)
theorem saving_sum4 (ha hb hc hd) : Saving ((a + b) + (c + d))
```

用途：把冻结残差四件 `farCount / insideHigh / outsideLow / outsideHigh` 的 `saving`
（若将来各自证出）两两合并成 `Saving frozenResidual`，再配合 `statementTarget_of_saving`
直接得到任务目标。已发布 `artifacts/b13/B13SavingAdd.lean`。

## 14. 四件组装定理（2026-12-02 22:05，kernel 已验证）

`B13StatementBridge.lean` 追加，`lake env lean` exit 0（log `b13ridge5.log`）：

```lean
theorem statementTarget_of_frozenParts_savings
    (h1 : GoldbachB13Reduction.Saving B13WindowDelivery.frozenParts.1)
    (h2 : GoldbachB13Reduction.Saving B13WindowDelivery.frozenParts.2.1)
    (h3 : GoldbachB13Reduction.Saving B13WindowDelivery.frozenParts.2.2.1)
    (h4 : GoldbachB13Reduction.Saving B13WindowDelivery.frozenParts.2.2.2) :
    statementTarget
```

即：只要四个部件（farCount / insideHigh / outsideLow / outsideHigh）各自 `‖·‖ = o(n)`，
任务即可提交。组装管道至此闭合：四件 saving → `saving_sum4`（或本地 `hadd`）→
`statementTarget_of_saving` → `statementTarget`。

## 15. `farCount` in the nondegenerate range（2026-12-02 22:20）

见 `docs/B13_FARCOUNT_BOUND.md`：n > 2^64 时 `C - M = -2·edge/L + O(1/L)`，
故 `|farCount| ≤ (2·edge+1)·V`，而 `V = Σ|w·mh|/L ≤ log·log³·polylog = O(log^5 n)`，
即 **`farCount = O(n^(63/64) log^5 n) = o(n)`**。数值用合成 edge（n/8）验证了 (★)。
其余三件仍带 `n/L` 主项，正是需要 B13 论文级相消的部分。

## 16. 更正：farCount 的 o(n) 未获证明（2026-12-02 22:35）

§15 的结论撤回：`C = (n-2·edge-1)/L - (frac A - frac B)`，frac 项是每对 O(1)，
因此 `farCount = -(2·edge+1)·T + R`，其中 `R = Σ w·mh·(frac B - frac A)`，只有平凡界
`|R| ≤ Σ|w·mh|`。T 有界则首项 o(n)，但 R 需要逐对相消——这是真正的算术内容，
不是计数技术问题。详见 `docs/B13_FARCOUNT_BOUND.md`（已更正，含合成 edge 数值验证）。

## 17. Verified end-to-end assembly (2026-12-02 22:30 CST)

`artifacts/b13/B13TaskDisplacement.lean` (module `Conjectures.Goldbach.B13TaskDisplacement`,
`lake build` green, 18,275 jobs) proves, for the frozen desk statement `B13Bridge.statementTarget`:

    theorem statementTarget_of_displacement
        (hmean : GoldbachB13Energy.EnergyMeanSmall B13WindowDelivery.frozenResidual)
        (hdisp : GoldbachB13Energy.DisplacementSmall B13WindowDelivery.frozenResidual) :
        B13Bridge.statementTarget

where

    EnergyMeanSmall f := forall e > 0, exists N, forall n >= N, Even n -> meanf f n n.sqrt <= e
    DisplacementSmall f := forall e > 0, exists N, forall n >= N, Even n ->
        forall j <= n.sqrt, norm (f n - f (n + 2*j)) <= e * n

The assembly is: `DisplacementSmall` + `EnergyMeanSmall` => `saving frozenResidual`
(`GoldbachB13Energy.saving_of_energy_mean_of_displacement`, Mathlib-only, verified),
then `saving frozenResidual` => `saving source` using the accepted
`B13WindowDelivery.frozen_distance : distance source frozenResidual` plus the verified
closure lemma `GoldbachB13Saving.saving_add`, finally
`B13Bridge.statementTarget_of_saving_source`.

So the *entire* residual content of the 10,611-character b13 task is the single
arithmetic estimate `DisplacementSmall frozenResidual` (with the mean side, which follows
from the accepted short-window/dyadic means only under the missing `inputBound` for the
frozen residual). The estimates are not proved; this file only fixes the interface and
machine-checks the reduction.

## 18. Interface caveat found (2026-12-02 22:45 CST)

The abstract `GoldbachB13Reduction.PointConc g` is the desk's own form

    forall e > 0, exists N, forall n >= N, Even n -> energyf g n <= meanf g n n.sqrt + e

i.e. *the point value is at most the window mean plus e*, not a norm bound.
Consequently `EnergyMeanSmall` (mean <= e) is **not** derivable from `PointConc`;
the two hypotheses of `B13TaskDisplacement.statementTarget_of_displacement`
(mean smallness and displacement) are independent inputs. A draft bridge
`pointConc -> energyMeanSmall` was therefore wrong and was deleted.

## 19. Class-count upper bound verified (2026-12-02 23:05 CST)

`artifacts/b13/B13CrtCount3.lean` (Mathlib-only, `lake env lean` exit 0):

    theorem B13CrtCount3.card_filter_modEq_le {L a b r : ℕ} (hL : 0 < L) :
        ((Finset.Ico a b).filter (fun t => t ≡ r [MOD L])).card ≤ (b - a) / L + 1

Together with `B13CrtTwoSided.card_filter_modEq_eq` this gives, for the single
residue class mod `L = lcm g h` cut out by `C n g h`,
`C = (n - 2·edge)/L + O(1)` with explicit control of both the upper and lower
boundary terms — the arithmetic input for the `n ↦ n + 2j` displacement
decomposition. The analytic (bilinear Kloosterman) part remains open.

## 20. Single-hypothesis final form (2026-12-02 23:20 CST)

`Conjectures/Goldbach/B13TaskDisplacement.lean` (package build exit 0):

* `energyMeanSmall_frozenResidual : GoldbachB13Energy.EnergyMeanSmall B13WindowDelivery.frozenResidual`
  — discharged from the two accepted desk mean theorems (`B13MeanTransfer.short_window`
  and `B13MeanTransfer.dyadic`, both with `e/2`), so this hypothesis is no longer open;
* `statementTarget_of_displacement_only (hdisp : DisplacementSmall frozenResidual) :
  B13Bridge.statementTarget` — the whole desk target now follows from the single
  remaining estimate
  `∀ e>0, ∃N, ∀n≥N, Even n → ∀ j ≤ √n, ‖frozenResidual n − frozenResidual (n+2j)‖ ≤ e·n`.

## 21. Window-growth brick (2026-12-02 23:15 CST)

`Conjectures/Goldbach/B13CrtWindow.lean` (`lake build` exit 0):

`theorem B13CrtWindow.card_window_add_le {L a b j r : ℕ} (hL : 0 < L) (hab : a ≤ b) :
  ((Finset.Ico a (b + 2*j)).filter (fun t => t ≡ r [MOD L])).card
    ≤ ((Finset.Ico a b).filter (fun t => t ≡ r [MOD L])).card + (2*j)/L + 1`

i.e. extending the window `[a,b)` by `2j` on the right adds at most `(2j)/L + 1`
elements of one residue class. Together with `B13CrtCount3.card_filter_modEq_le`
this is the elementary half of the displacement bound: for each pair `(g,h)` the
counts at `n` and `n+2j` differ by `O(j/L + 1)` in the same CRT class. The
weighted summation over the rows (`(g,h) ∈ X × longLow`) is the remaining
arithmetic input; the analytic input stays `DisplacementSmall frozenResidual`.

## 22. The displacement sum, precisely (2026-12-02 23:25 CST)

The remaining quantity is not a fixed-index sum.  In the frozen statement every
index set is a function of `n`:

* `X n = ((Icc (U+1) (B1*B2)).filter (fun a => K < a - 1 ∧ U < a))`, `U = n^(1/16)`,
  `B1 = floor(n^(1/3))`, `B2 = floor(n^(63/64))`, `K = floor(n^(11/256))`;
* `longLow n = fun h => h.2 ∈ (Icc (U+1) K) ∧ filter (U < b)` with `h = (b2, d)`,
  so its elements move when `n` moves;
* the weight `w n i` and the count `C n g h` both depend on `n`.

Hence

```
frozenResidual n = Σ_{i ∈ X n} Σ_{j ∈ longLow n} (w n i * (-(μ j.2) * Λ j.1))
                     * (if diagonal n g h then ... else C n g h - gcd g h * n / (g*h))
```

and its displacement is a *difference of two sums over different index sets*.
There is no bijection between `X n × longLow n` and `X (n+2j) × longLow (n+2j)`:
rows can enter or leave between `n` and `n+2j`, so per-row bounds
(`|C(n+2j,g,h) - C(n,g,h)| ≤ 2j/L + O(1)`, see §21) do not sum to `o(n)` without a
matching/cancellation argument over the changing row set.  This is exactly the
gap the discussion thread #7344 describes as "genuine bilinear oscillation" plus
"rows entering/leaving"; the elementary counting bricks only control rows that
are present at both ends.

## 23. Row-set drift is linear in j (2026-12-02 23:30 CST)

`tools/b13_rowdiff_probe.py` measures, for `n` and `n' = n + 2j`, the cardinality
of the symmetric differences of the two index sets (exact interval bookkeeping per
`a`, hence no sampling error):

| n | j | |X n| | |X n'| | |X ΔX'| | |longLow n| | |longLow Δ| |
|---|---|---|---|---|---|---|---|
| 10^5 | 1 | 193,897 | 193,902 | 5 | 52 | 0 |
| 10^5 | 316 | 193,897 | 195,124 | 1,227 | 52 | 2 |
| 10^6 | 1 | 2,527,090 | 2,527,092 | 2 | 189 | 0 |
| 10^6 | 1000 | 2,527,090 | 2,532,144 | 5,054 | 189 | 0 |
| 10^7 | 1 | 31,114,311 | 31,114,315 | 4 | 614 | 0 |
| 10^7 | 3162 | 31,114,311 | 31,133,982 | 19,671 | 614 | 2 |

Two clean facts:

* `|X n Δ X (n+2j)| ≈ 6.2·j` (linear in `j`, independent of `n` up to the small
  `log(B1/U)` factor), i.e. the unmatched rows are `O(j)`, a `o(|X|)` fraction;
* `|longLow n Δ longLow (n+2j)| ≤ 2`: only boundary rows at `b = K n` and rows hit
  by the divisibility change `b ∣ n` vs `b ∣ n+2j` can differ.

So the "rows entering/leaving" obstruction is quantitatively small (`O(j)` of
them); the hard part is the per-row `C` difference of the *matched* rows, which is
controlled by §21's `card_window_add_le` (`O(j/L + 1)` per row) but whose weighted
sum is the same analytic object as `farCount` itself.

## 24. Class-shift bound (2026-12-02 23:45 CST)

`Conjectures/Goldbach/B13CrtClass.lean` (exit 0):

* `div_le_div_add_one {L x y} (hL : 0 < L) (h : x ≤ y + (L-1)) : x / L ≤ y / L + 1`
  (via `Nat.add_div_le_div_add_div_add_one` and `(L-1)/L = 0`);
* `card_class_shift_le {L a b r r'}`: two offsets in the same length-`L` window
  give counts differing by at most one in either direction.

Together with §21 this closes the elementary counting toolkit for the
displacement: a row present at both `n` and `n+2j` has
`|C(n+2j,g,h) - C(n,g,h)| ≤ (2j + L)/L + O(1)`, where the class shift costs
`O(1)` and the window extension `O(j/L)`.

## 25. Matched-row displacement bound (2026-12-02 23:55 CST)

`B13CrtClass.card_displacement_le` (exit 0): for a row present in both windows
(`r, r' < b`, both offsets in `[a, a+L)`),

```
|C(n+2j,g,h) - C(n,g,h)| ≤ (2*j)/L + 2
```

in either direction.  Combined with §23 (`O(j)` rows actually enter/leave, `≤ 2`
for longLow) and §24, every elementary ingredient of the displacement bound is now
kernel-checked; what remains is the weighted summation against the analytic
cancellation (the B13 core).
