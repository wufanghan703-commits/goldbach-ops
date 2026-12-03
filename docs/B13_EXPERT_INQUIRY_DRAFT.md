# 专家征询草稿（未发布，等待批准）

## 一句话问题

我们需要对三线 Kloosterman 型和

`B = Σ_{k ≤ K} c_k Σ_{g,h} α_g β_h e(k n ḡ/h)`

在 `M = n^{0.665}`, `N = n^{0.516}`, `K = n^{0.24}`, `|α_g|,|β_h| ≤ 1` 的参数区间证明 `B = o(n)`（每个 k 的单项允许 n 量级）。已发表的最强三线界（Bettin–Chandee 2018 Thm1、Wright 2026 II Thm2.1）在该参数点给出 `n^{1.24}`–`n^{1.27}`，距 `o(n)` 差 `n^{0.24}`。

## 背景（可供论坛帖使用）

- 对象来自 Goldbach 分解的点态集中估计：`e(k n ḡ/h)` 是分母为 h、分子为 g 的 Kloosterman 分数相位，`g,h` 分别落在 `[n^{0.484}, n^{0.665}]`、`[n^{0.496}, 2n^{0.516}]`，`k` 是 Fourier 频率（Erdős–Turán 截断）。
- 等价形式：`Σ_k c_k S_k(n) = H(n) − (n − 2·edge)·W + o(n)`，其中 `H(n)` 是精确行计数、`W` 是权重和；主项已消去，剩下就是三线和。
- 已知：DFI 1997、Bettin–Chandee 2018、Fouvry–Radziwiłł 2022、Wright 2026 I/II 全部核对过，形状最匹配的是 BC Thm1 / Wright II Thm2.1；该参数下都不够。
- 问题：是否存在对 `k` **平均**（而非逐 k）的三线 Kloosterman 界，能在 `M≈n^{2/3}`, `N≈n^{1/2}`, `K≈n^{1/4}` 给出指数 `<1`？或者该参数区间是否已有未发表/预印本的改进？

## 邮件版（英文）

Subject: A trilinear Kloosterman estimate at M≈n^{2/3}, N≈n^{1/2}, K≈n^{1/4}

Dear Professor …,

I am working on a pointwise estimate for Goldbach-type exponential sums which reduces to the trilinear Kloosterman form
B = Σ_{k≤K} c_k Σ_{g,h} α_g β_h e(k n ḡ/h),
with g ∈ [n^{0.484}, n^{0.665}], h ∈ [n^{0.496}, 2 n^{0.516}], K = n^{0.24}, |α|,|β| ≤ 1, and n large.

The best published bounds I can locate — Bettin–Chandee (Adv. Math. 2018, Thm 1) and Wright (arXiv:2608.27732, Thm 2.1) — give n^{1.24}–n^{1.27} at this point, whereas the application needs o(n), i.e. an exponent below 1 (ideally with averaging over k, since the individual c_k are not small).

Do you know of any unpublished or recent work giving a bound below n at this range of parameters, or of an obstruction showing that the current technology cannot reach it? I would be grateful for any pointer.

Best regards,
…
