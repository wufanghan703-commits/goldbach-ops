# B13 点态位移：DFI/Kloosterman 路线评估

日期：2026-12-02。状态：b13 点态任务已按 `missing_lemma` 归还；本文记录“若继续啃，需要什么”。

## 已验证的约化（本地、绿）

模块 `Conjectures.Goldbach.B13PointTaskReal`（`lake build` 18,267 jobs）：

```lean
theorem B13PointTask.task_iff_saving_source :
    PointConc B13WindowDelivery.frozenResidual ↔
      B13MeanTransfer.saving B13EarlyTransfer.source
```

- `energyf_eq_desk` / `meanf_eq_desk`：抽象 energy/mean 与 desk `B13MeanTransfer.energy/mean` 是 `rfl` 相等。
- 窗口均值小由两个 accepted 姊妹结果给出：`B13MeanTransfer.short_window`（`mean √n ≤ mean n + ε`）与 `B13MeanTransfer.dyadic`（`mean n ≤ ε`）；输入 `B13WindowDelivery.original_mean`、`frozen_distance`。
- 结论：本题 ⟺ `saving B13EarlyTransfer.source`（混合积分 `mixedIntegral n (bandCoefficient n (cutoffB n) (upperCut n) Λ)` 的逐点 `o(n)`），也即整个 b13 `frozenGoal` 的最后一个合取项。

## 已形式化的位移形式（讨论区 #7344，Mtrya）

`B13DisplacementReduction.saving_of_displacement`：若

1. 窗口均值小（已有，见上），且
2. 对每个 `j ≤ √n` 有 `‖f n − f (n+2j)‖ ≤ ε·n`（uniform displacement），

则 `saving f`。所以剩下的唯一数学闸门是 **位移差分的逐点估计** `‖source n − source (n+2j)‖ = o(n)`，`j ≤ √n`。

## 为什么经典 DFI 界停在 `n^{1.02}`

- `farCount` 的命中指示子逐点按 Dirichlet 特征/加法特征展开，得到 `S_k(n) = Σ_{g,h} α_g β_h · e(k·n·ḡ/h)`，即 Duke–Friedlander–Iwaniec / Bettin–Chandee 型双线性/三线性和。
- DFI（Invent. Math. 128 (1997) 23–43）与 Bettin–Chandee（Adv. Math. 328 (2018) 1234–1262）给出的抵消在带宽与模长平衡（`m ≍ n`）时才达到 `n^{1/2+ε}` 级；本题的薄带 `(cutoffB, cutoffH)` 与 `j ≤ √n` 的短位移使误差只压到 `n^{1.02…}`，差一个幂次。
- Fouvry–Radziwiłł（Ann. Sci. ENS 55 (2022) 537–568；arXiv:1812.00562）把 dispersion 用于不平衡卷积的 level of distribution，是可能补上这半个幂次的现代工具，但需要把其主定理完整形式化才有意义。

## 若要继续：最小可做项

1. 把“离散、可完全形式化”的部分做完备用（不依赖解析估计）：
   - `B13FarCountHitUnique`（`C ∈ {0,1}`）的本地复证与泛化；
   - `average_le_of_eventual_energy`、`energy_le_iff` 一类代数桥（已在抽象文件里）；
   - 位移引理 `saving_of_displacement` 的 Mathlib 版（纯 `ε` 论证，不需要解析输入）。
2. 等 desk 把点态任务拆成更细的 cut 子任务（若出现，立即认领，用已验证的等价关系拼装）。
3. 不做：把 DFI/BC 定理当公理写进提交文件（desk 不接受假设，且违反“不调包”精神）。

## 参考

- W. Duke, J. Friedlander, H. Iwaniec, *Bilinear forms with Kloosterman fractions*, Invent. Math. 128 (1997) 23–43.
- S. Bettin, V. Chandee, *Trilinear forms with Kloosterman fractions*, Adv. Math. 328 (2018) 1234–1262.
- E. Fouvry, M. Radziwiłł, *Level of distribution of unbalanced convolutions*, Ann. Sci. ENS 55 (2022) 537–568; arXiv:1812.00562.
