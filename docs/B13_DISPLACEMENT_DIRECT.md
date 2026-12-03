# b13 直接路线（DisplacementSmall frozenResidual）——状态 2026-12-04

## 已 kernel 验证的通用引理（`artifacts/b13/B13DisplacementDirect.lean`，commit a6edc8a）

1. `B13Direct.abs_sum_sub_le_of_subset`: `‖Σ_{i∈s∩t} f i − Σ_{i∈s} f i‖ ≤ Σ_{i∈s\t} ‖f i‖`。
2. `B13Direct.abs_sum_sub_sum_le`（双边）：`‖Σ_{i∈s} f i − Σ_{i∈t} g i‖ ≤ Σ_{i∈s∩t} ‖f i − g i‖ + Σ_{i∈s\t} ‖f i‖ + Σ_{i∈t\s} ‖g i‖`。
3. `B13Direct.abs_sum_mul_sub_le_of_count_diff`（公共行）：若 `∀ i∈s, ‖c2 i − c1 i‖ ≤ 1`，则
   `‖Σ_{i∈s} w i·c2 i − Σ_{i∈s} w i·c1 i‖ ≤ Σ_{i∈s} ‖w i‖`。

## 尚缺的两类输入

- **行集进出**：`Xf`/`longLow` 随 n 变；已有 `B13XDrift.Xf_sdiff_subset_filter`、`B13XDriftTotal.Xf_sdiff_card_le`、`Xf_symm_card_le` 控制基数，但转成加权和还需 `Σ_{i∈s}‖w i‖` 的 `n^{o(1)}` 估计（Mathlib 只有 `τ(m) ≤ m`）。
- **窗口/计数变化**：`B13RowDisplacement.int_displacement_le_one` 给 `|C_int n − C_int m| ≤ 1`；ramp 滑动每行 ≲ `n^{0.004}`；`muWeight_drift`、`FPrime_drift` 给权重漂移；但 `Σ_rows w·(C n − C m)` 的符号无显式规律 ⇒ 仍需 (g,h) 等分布（即原缺口）。

## 结论

直接路线把"位移"拆成可形式化的行集/计数/权重三块，三块的控制引理已全部 kernel 验证；
剩余唯一未证的是"加权计数差之和 = o(n)"（整数计数差逐行 ≤1 但总和的符号不可控）。
该残项与 `saving source` 等价，属同一解析缺口。