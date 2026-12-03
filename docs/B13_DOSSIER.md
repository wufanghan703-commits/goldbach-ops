# b13 点态题：形式化档案（dossier）

任务：`L-goldbach-b13-residual-point-concentration`（desk，459 分，租约 working，分支
`goldbach/L-goldbach-b13-residual-point-concentration/bd2b6560`）。

## 1. 冻结语句

10,611 字符、88 个 `let`，最后一行

```lean
∀ e : ℝ, 0 < e → ∃ N, ∀ n ≥ N, Even n → energy n ≤ mean n n.sqrt + e
```

其中 `residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)`，
`energy n = (‖residual n‖ / n)^2`，`mean n H = (∑_{j≤H} energy (n+2j)) / (H+1)`。

## 2. 已验证归约链（全部 kernel 通过、仅 Mathlib 或本仓库已验证件）

| 文件 | 关键声明 |
|---|---|
| `B13StatementBridge.lean` | `statementTarget`（逐字复刻）；`statementTarget_iff_pointConc`；`statementTarget_iff_saving_source`；`statementTarget_of_saving`；`statementTarget_of_saving_source` |
| `B13PointTaskReal.lean` | `windowMeanSmall_frozenResidual`；`B13PointTask.task_iff_saving_source : PointConc frozenResidual ↔ saving source` |
| `B13TaskDisplacement.lean` | `energyMeanSmall_frozenResidual`；`statementTarget_of_displacement_only (hdisp : DisplacementSmall frozenResidual) : statementTarget` |

语义：整道题 ⟺ `DisplacementSmall B13WindowDelivery.frozenResidual`
（`∀ ε>0, ∃N, ∀n≥N, Even n → ∀ j ≤ √n, ‖frozenResidual n − frozenResidual (n+2j)‖ ≤ ε·n`）。

## 3. 计数工具（kernel 通过）

- `B13CrtCount.card_filter_dvd_le`；
- `B13CrtTwoSided.card_filter_modEq_eq`（精确计数）；
- `B13CrtCount2.card_le_of_pairwise_modEq`；
- `B13CrtCount3.card_filter_modEq_le`；
- `B13CrtResidue.lcm_dvd_sub` / `modEq_lcm`；
- `B13CrtClass.div_le_div_add_one` / `card_class_shift_le` / `card_displacement_le`（单行 C 的位移界）；
- `B13RowDisplacement.C_le_one` / `int_displacement_le_one` / `card_inter_eq_card_sub_sdiff`；
- `B13XDrift.InX_drift_left/right`、`Xf_mono_*`、`B13XDriftCount.drift_card_le`、`B13XCard.card_Xf_le`；
- `B13WeightDrift.sum_divisors_filter_diff` / `abs_sum_divisors_filter_diff_le`；
- `B13FPrimeDrift.abs_FPrime_sub_le`；
- `B13WeightDrift3.muWeight_drift` / `rowWeight_drift`；
- `B13SavingClosure`（`saving_zero/neg/add/sub/smul/congr`）；
- `B13DisplacementEnergy.saving_of_energy_mean_of_displacement`。

## 4. 唯一缺口

`DisplacementSmall frozenResidual`。三条独立路线都差一档：

1. L²/Cauchy–Schwarz 只给 `O(n polylog)`；
2. 逐点指数和（即使 GRH）不够；
3. 窄带 DFI/Kloosterman 双线和：已发表界（DFI 1997 Thm 1–3）在我们参数下
   加权仍差 `n^{0.03+ε}`（见 `docs/B13_WHAT_REMAINS.md` §26 的指数表；
   DFI 从 `k=1` 起就不够，不是尾段问题）。

## 5. 复现

```
cd gb-mertens\lean
lake build Conjectures.Goldbach.B13TaskDisplacement
lake env lean Conjectures\Goldbach\B13FPrimeDrift.lean
lake env lean Conjectures\Goldbach\B13WeightDrift3.lean
```

## 6. 结论

形式化侧已把整题压缩成一条显式估计；剩余部分是 B13 论文核心的等价问题，
不是工程量问题。任何 ACCEPT 都需要新的解析输入。

## 7. 语句一致性核对（2026-12-03）

`B13Bridge.statementTarget` 与领取回执里的冻结语句逐字一致（双方去空白后均为 9,579 字符，
比对脚本 `b13/check_statement.py`）：这是提交前的硬性要求，避免 statement mismatch。

## 语句形状覆盖（2026-12-03）

- C：B13CrtShape.filter_window_dvd_eq_ico 证明冻结语句的 (Icc 1 (n-1)).filter (...) 窗口与 Ico (edge+1) (n-edge) 窗口相等；C_le_one_window / C_le_main_window / C_close_main_window 均以语句原样形状陈述。
- X：B13XDrift.Xf 与语句 let X 逐字一致（U n < i.1 ∧ i.1 ≤ B1 n ∧ 1 ≤ i.2 ∧ i.2 ≤ n ∧ Lcap n < i.1*i.2 ∧ i.1*i.2 ≤ n），Xf 的漂移界直接适用于语句。
- arCount 行和：bs_double_sum_dev_le（偏差项）+ bs_edge_main_le（主项）已就位；行漂移用 B13XDriftCount.drift_card_le。
