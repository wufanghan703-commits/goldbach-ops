# b13：`farCount` 漂移的三分量分解（供交接）

目标：控制 `‖residual (n+2j) − residual n‖`（`j ≤ √n`），最终喂给
`B13BlackBox.statementTarget_of_kloostermanInput`。

已验证的工具（均在 ops-repo `artifacts/b13/`）：

## A. 下标集漂移（行进出）

- `B13XDrift.Xf_sdiff_subset_filter` / `Xf_sdiff_card_le`：`X m \ X n` 的每一行满足
  `i.1 ≤ U n ∨ i.1*i.2 ≤ Lcap n ∨ B1 n < i.1 ∨ m < i.1*i.2`，
  四类计数分别由 `B13XDriftCard.{high,low,product_low,product_high}_card_le` 界定。
- `B13XDriftX.X_sdiff_card_le`：把它搬到冻结的 `X` 上（`X_eq_Xf` 是 `rfl`）。
- j-层：`longLow` 在 `n → n+2j` 下只有两类进出：
  `b = K n` 边界行、以及 `b ∣ n` 与 `b ∤ n` 互换的行（`b` 为 `longLow` 的素数分量）。
- `B13CrtClass.card_displacement_le`：匹配行的计数差 `|C(m,g,h) − C(n,g,h)| ≤ 1`。
- `B13FarCountHit.card_hit_le_one`：`lcm g h > n−1` 时 `C ≤ 1`（行内至多一个解）。

## B. 公共行的值变化

- 行权重 `w n i = (Σ_{d|a, U n<d} μ d)·FPrime (PL n) b`：
  - `B13WeightDrift3.muWeight_drift : |muWeight U a − muWeight V a| ≤ V − U`（`U ≤ V`）；
  - `B13FPrimeDrift.abs_FPrime_sub_le : |FPrime P m − FPrime Q m| ≤ 4(Q−P)log m`；
  - `B13WeightDrift3.rowWeight_drift` 合成：`≤ (U m−U n)·E + D·4·(PL m−PL n)·log`。
- 计数 `C n g h = (n−2·edge n)/L + O(1)`：`B13CrtLower.card_ge_window`、
  `B13CrtDeviation.card_close_main`、`B13CrtShape.C_close_main_window`。
- `B13DisplacementDirect.abs_sum_mul_sub_le_of_count_diff`：公共行上
  `‖c2 i − c1 i‖ ≤ 1 ⇒ ‖Σ w·c2 − Σ w·c1‖ ≤ Σ‖w‖`。
- 窗口/对角线谓词翻转只发生在 `O(1)` 个边界行（`k=0` 当 `edge < g`，`diagonal` 只对
  `|g−h| ≤ n^{2/5}` 的行）。

## C. 剩余缺口（数学，不是形式化）

`farCount` 的公共行项是 `Σ w·((C(m,g,h) − m·d/(gh)) − (C(n,g,h) − n·d/(gh)))`；
其绝对值**没有**显式符号规律，只有 `Σ|w| = Θ(n^{1.18})` 的平凡界；要得到 `o(n)`，
需要 `(g,h)` 在窄带上的等分布（三线 Kloosterman 型，已发表最好为 `n^{1.18}`–`n^{1.27}`，
见 `B13_LITERATURE_2026-12-04.md`）。

因此本文件的三分量分解能给出 `‖farCount(m) − farCount(n)‖ ≤ Σ|w| ≪ n^{1.18}`，
但要 `o(n)` 仍必须补 C —— 与 `B13_OPEN_PROBLEM.md` 的结论一致。

## 复现

```
cd D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens\lean
$env:GIT_CONFIG_COUNT='0'; $env:ELAN_HOME='D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\elan-home'
lake build Conjectures.Goldbach.B13XDriftX Conjectures.Goldbach.B13DriftSplit
```
