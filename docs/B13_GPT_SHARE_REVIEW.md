# ChatGPT 共享会话审阅（cx_6b11ca8bf7c48191a7b62ac8ee0ed513）

结论：是本任务早前（Codex 侧）的同一道 b13 题的长会话，内容为我们已有工作的纸面版，
**没有可直接闭合 DisplacementSmall 的新工具**。值得抽取的三点：

## 1. farCount 中 `¬ p ∣ n` 筛选可删（结构性简化）

- `longLow` 的 `¬ p ∣ n` 在 farCount 中恒被其他条件蕴含：若 `p ∣ n` 且 `p ∣ h`，
  则 `p ∣ gcd(h,n)`；而 `insideLow` 要求 `gcd(h,n) ≤ ⌊n^{1/128}⌋ < p`（p > ⌊n^{1/16}⌋），矛盾。
- 价值：删掉该筛选不改变 farCount 的任何值 ⇒ 位移差的这一项恒为 0，可减少一个分支。
- 需在 Lean 侧核实该推论与我们冻结语句的 `lowKept`/`insideHigh` 谓词逐字对应后再用。

## 2. ramp 单步恒等式（纸面，可形式化）

`ramp m ((x+t) mod m) − ramp m x = 1_{x+t≥m} − t/m`（0 ≤ x,t < m）。
可直接形式化为 `B13RampStep`，用于把 ramp 差拆成"跨端点指示 + 常数"，与我们的行分解互补。

## 3. farCount 的零频 = A/m（纸面）

对有效分支 `d=(g,h) ∣ n`, `m=h/d`, `A=⌊(n−1)/g⌋`，有限 Fourier 零频恰为 `A/m`，
与冻结主项差 `O(n^{511/768+ε})`；高频尾部经平滑与分部积分可压到 `o(n)`，
但低频系数 `≈A/m` 乘的模逆元相位和仍需抵消 —— 与我们的结论一致（缺口 = 加权 Kloosterman 相位和）。

## 与本仓库已验证结果的关系

- 已在 Lean 中验证：`C` 的计数恒等式（`B13Crt*`）、`C≤1`（`B13FarCountHit`）、
  行集漂移四类界（`B13XDrift*`）、公共行计数差（`B13Direct.abs_sum_mul_sub_le_of_count_diff`）。
- 会话中「已编译 count_witness_unique / shared_factor_support」与我们的 `B13FarCountHit`、
  权重漂移引理同层级，不构成新的可提交素材。
- 因此该链接对"提交"没有直接帮助；可用作核对与补强的参考。
## 核对（2026-12-04 04:15）：`¬ p ∣ n` 冗余性的语句级验证

- 语句 `statement.txt:103` 的 `longLow` 过滤器确实含 `j.1.Prime ∧ ¬j.1 ∣ n`；`farCount`（`statement.txt:156-164`）
  的分支谓词是 `lowKept n g h ∧ g.gcd h ∣ n ∧ ¬(g*h ≤ narrowProduct n)`。
- `lowKept`（`statement.txt:109-111`）含 `originalInside n g h`，后者（`:71-74`）含
  `v.gcd n ≤ ⌊n^{1/128}⌋`，此处 `v = vl j = g`? 注意：farCount 里 `h := vl j`，`g := u i`。
- 于是若 `p = j.1 ∣ n` 且 `p ∣ h`（`h = p·a`），则 `p ∣ gcd(h,n) ≤ ⌊n^{1/128}⌋`，
  只需 `p > n^{1/128}` 即矛盾。据 `Y` 的构造 `p ∈ (n^{1/16}, n^{33/64}]`，故成立。
- 结论：在 `farCount` 内可把 `¬ j.1 ∣ n` 从 `longLow` 去掉而不改变每个 n 的值；
  形式化为 `farCount_congr_of_drop_p_not_dvd`。**前置**：先把 `Y`、`u`、`vl` 的定义暴露为顶层 def（与 88 个 let 的重定义同一工程）。
