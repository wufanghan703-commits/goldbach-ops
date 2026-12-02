# B13 点态界：计数路线（FW-9001..FW-9004 映射与 Lean 引理清单）

状态：研究设计稿（2026-12-02 19:00）。目标命题：`L-goldbach-b13-residual-point-concentration`
（459 分，租约持有）。已核实：`statementTarget ↔ PointConc frozenResidual ↔ saving source`
（`artifacts/b13/B13StatementBridge.lean`，exit 0）。

## 残差的四个显式部件

`residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)`，其中

- `farCount n = Σ_{i∈X n} Σ_{j∈longLow n} [lowKept(u_i,vl_j) ∧ gcd(u_i,vl_j) ∣ n ∧ u_i·vl_j > narrowProduct n] · w_i · (−μ_{j.2}) · Λ_{j.1} · D(n,u_i,vl_j)`
- `D(n,g,h) = 0` if `diagonal` or `g ≤ ⌊n^{217/512}⌋`, else `C(n,g,h) − gcd(g,h)·n/(g·h)`，
- `C(n,g,h) = #{t ∈ [1,n−1] : g∣t ∧ h∣(n−t) ∧ edge < t ∧ edge < n−t}`，`edge = ⌊n^{63/64}⌋`。

`X n`：`u = a·b`，`a ∈ (⌊n^{1/16}⌋, ⌊n^{1/4}⌋]`，`b ≤ n`，`u ∈ (⌊n^{3/10}⌋, n]`。
`longLow n`：`Y n` 中 `b` 素数、`b∤n`、`b·c > stepCap = ⌊n^{1/16}⌋·⌊n^{111/256}⌋`。
实测（`tools/b13_sizes.py`）：`|X| = Θ(n)`，`|longLow| ≈ n^{33/64}/log n`，原始对子 = Θ(n^{97/64}/log n)。

## 引理 A：单一同余类的计数差（可形式化，工作量中等）

```lean
lemma count_C_sub_main_le (n g h : ℕ) (hg : 0 < g) (hh : 0 < h)
    (hd : g.gcd h ∣ n) (hn : 0 < n)
    (hgh : 2 * ⌊(n:ℝ)^(1+3/8192:ℝ)⌋₊ < g * h) :
    |(C n g h : ℝ) - (g.gcd h : ℝ) * ((n:ℝ)/((g:ℝ)*(h:ℝ)))| ≤ 2
```

证明要点：`t` 在 `(edge, n−edge)` 内取一个模 `gh/d` 的同余类（`d = gcd g h`），
区间长 `n − 2·edge`，故差 = `|n − 2edge − (n − 2edge)/m 取整误差|` 的量级，
`error ≤ 1 + 2·edge·d/(gh) ≤ 1 + 2·n^{63/64}·n^{1/4096}/n^{1.00366} < 2`。

## 引理 B：过滤后的对子数（需要新的计数）

实测“真正贡献”的对子数（过 `lowKept`、`gcd|n`、`gh > narrowProduct`、非对角、`g > n^{217/512}`）：

| n | 原始对子 | 贡献对子 |
|---|---|---|
| 1e4 | 8.6e4 | 379 |
| 2e4 | 2.27e5 | 968 |
| 5e4 | 9.9e5 | 3646 |
| 1e5 | 3.1e6 | 3554 |
| 2e5 | 1.0e7 | 12616 |

目标形式：`#{pairs} ≤ n^{1-δ}`（δ>0 任意小即可），或直接对带权和做相消。

## 引理 C：带权相消（真正的硬点）

```lean
lemma farCount_sublinear : ∀ ε > 0, ∃ N, ∀ n ≥ N, Even n → |farCount n| ≤ ε * n
```

这是 B13 的核心（对应 `saving source`），需要双线性 Möbius×指数和的 large-sieve 型估计；
`split-3.md` 的 FW-9001（Bézout 区间）、FW-9002（mask 交叉格）、FW-9003（det 截断）是它的算术骨架。

## 数值探针

`tools/b13_far_probe.py` 精确计算 `farCount n`（`C` 用 CRT 闭式 + 已验证 300/300 随机对照）。
目前结果：n=1e4 `651.7 (0.065n)`；n=2e4 `1816.0 (0.091n)`；n=5e4 `9351.1 (0.187n)`；n=1e5 `9440.4 (0.094n)`；
贡献对子 379 / 968 / 3646 / 3554 / 12616；n=2e5 时 `farCount=36546 (0.183n)`。
比值在 0.06–0.19 之间波动并在 2e5 回到高位，看不出单调收敛到 0。`insideHigh` 的精确探针见 `tools/b13_inside_probe.py`：n=1e5 时 `insideHigh = -19.92`（-2.0e-4 n，65,106 对），
即**离散部件里 farCount 占绝对主导**，saving 只能来自 `outsideLow + outsideHigh`（外区窗口积分）与它的相消。
比值缓增，说明 farCount 自身不是 o(n)；真正的 saving 出现在与 `insideHigh/outsideLow/outsideHigh` 合并时。
