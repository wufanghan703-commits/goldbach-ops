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
