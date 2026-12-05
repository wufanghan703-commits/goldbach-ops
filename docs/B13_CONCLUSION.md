# b13 点态题：结论与缺口的精确陈述（2026-12-05）

## 任务
`L-goldbach-b13-residual-point-concentration`（459 分，租约 working）。
冻结语句：`∀ e>0, ∃ N, ∀ n≥N, Even n → energy n ≤ mean n n.sqrt + e`。
**从未提交到 desk**（主分支无该文件、无 Published 记录）。

## 已验证（kernel，Mathlib-only，全部在 artifacts/b13/）
- 语句一致性：`B13TopDefs` 的 `B13D.target` 与 `B13Bridge.statementTarget` 由 `rfl` 相等，
  且与领取回执逐字一致（9,579 字符）。
- 等价链：`statementTarget ⟺ PointConc frozenResidual ⟺ saving source`
  `⟺ DisplacementSmall frozenResidual ⟺ DfSmall frozenResidual`。
- 计数工具：`C = (n−2edge)/lcm(g,h) + O(1)`（上下界）、`n ≤ 2·edge` 时 `C ≡ 0`、
  `X = Xf` 桥、行集进出四类界与总界、`¬p∣n` 冗余筛除、`Σ_{f|A} c_f(x) = A·[A∣x]`。

## 三条否证（均写入 B13_TAIL_NOTE.md，均针对 `F ≍ √n` 段）
1. `1/F` 来自 `1/φ(A)`（`A = k f`）的调和平均，不是模数个数项。
2. Ramanujan 补集尾界：`A=293` 时尾和/`A ≈ 0.9966`，`A^{1/2+o(1)}` 为假。
3. 块内精细 `QM` 界：`q > n^{1/2-1/64}/b`、`Q ≪ n^{33/64}`、`M ≪ n/(Dq)`
   ⇒ `√(QM) ≪ n^{0.5156}√(b/D)` ⇒ 块界 `n^{1.016+ε}/k`（`D=b=1, F=√n`），仍 ≥ n。

## 缺口的精确陈述
需要对 `D=1`、`F ≍ √n`、`b` 小、`s=1` 的块证明

    |Σ_{f | lcm(g,h), f≍√n} Σ_m β_m(t) χ_f(m)| ≪ n^{1−δ}

（`β_m = Σ_{cv=m} α_c c^{it} W(v)`，`|β_m| ≪ n^ε`），
即窄带三线 Kloosterman 的**跨行符号相消**。已发表最强 `n^{1.18}–n^{1.27}`；
`verified-imports` 6,637 模块中相关条目均为命题存根。

## 若有人要继续
先要补的是 `Σ_{f|A,f>√A} c_f(x)` 的**非项式**界（项式界已被反例否掉），
或直接给出上述跨行和的 `n^{1−δ}` 估计。前者需要 Ramanujan 和理论（Mathlib 无 `ramanujanSum`）。

## 状态
租约 `State: working`，未释放；无提交；本文件为终稿记录。
