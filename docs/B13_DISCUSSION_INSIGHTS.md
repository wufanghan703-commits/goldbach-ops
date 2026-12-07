# B13 discussion #7344 — 关键洞察汇总（2026-12-02 22:0x）

来源：https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7344
（本地存档 `D:\CR400BF-5033\Documents\...Discussion #7344.html`，正文抽取见
`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\discussion_7344_text.txt`）。

## 1. 目标对象（nimitzlin / Mtrya）

`frozenGoal := ∀ e>0, ∃ N, ∀ n ≥ N (n 偶), ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e·n`，
`Jdeep n u v = ∫_{t ∉ wideArcs n} S n u t · S n v t · E(−n t) dt`。
本题（我们的 `statementTarget`）⟺ `saving start` ⟺ `saving source` ⟺ `‖Jdeep‖ = o(n)`。

## 2. 核表示（Mtrya，已由 qiyehan 形式化为 `DeepArcKernel.lean`）

`Jdeep(n) = Σ_{m=−n}^{2n} C(n+m)·K_n(m)`，`C(m)=Σ_{k+l=m} τ₁(k)τ₃(l)`，
`K_n(m) = ∫_{deep} e(mt)dt = −∫_{excluded} e(mt)dt`（m≠0），
`|K_n(m)| ≤ min(1/(π|m|), meas(excluded))`，`meas(excluded) = O((log n)²/n^{1/3})`。
另有 `Σ_m K_n(m) = 0`，于是 `Jdeep(n) = Σ_m (C(n+m)−C(n))·K_n(m)`（主项被核湮灭）。

qiyehan 补充：`|K_n(m)| ≤ 1/(π|m|)` 对区间并不自动成立（逐区间求和只给 #intervals·2/(π|m|)），
逐 m 可用的无条件界只有体积支 `|K_n(m)| ≤ vol(wideArcs)`；其余必须靠 m 方向的真实相消。
qiyehan 已形式化 `B13WideArcVolume.lean`：`volume(wideArcs) ≤ 1024·(log₂(n+2))²/n^{1/3}`。

## 3. 三条标准路线都原理性差 polylog（Mtrya 定量）

- (a) Cauchy–Schwarz + Parseval：`|Jdeep| ≲ n·(log n)^{C}`；
- (b) 点态指数和：`sup_deep|S₁|·‖S₃‖₂`，即使 GRH 级点态界也只到 `n·polylog`；
- (c) 逐 m 拆分：每块仍 `n·polylog`，必须用 m 方向相消（双线性振荡）。

## 4. 位移界 = DFI 双线性形式，差 n^{0.03+ε}（Mtrya）

θ-部分含 `s₀/h = (n·g⁻¹ mod h)/h` 与 `n/(gh)` 的分数部分，即
`S_k(n) = Σ_{(g,h)=1} α_g β_h · e((k·n)·ḡ/h)`，正是 Duke–Friedlander–Iwaniec
(Invent. Math. 128, 1997) 的 bilinear form with Kloosterman fractions。
已发表界（DFI / Bettin–Chandee / 三线性 BFKMM）在我们的细双曲带
（`g ∈ (n^{0.484}, n^{0.665}]`、`h ∈ (n^{0.496}, 2n^{0.516}]`、`gh > 2n^{1.0004}`）
每 dyadic 块只给 `n^{1.02...}`，代入 Erdős–Turán 权衡后 `≈ n^{1.027}·K^{3/8}`，仍 ≫ n。

结论：**整个 B13 浓度程序卡在"强于 DFI 的逐点/局部双线性估计"**；
位移界与浓度等强度（尖峰场景下位移 ≈ 点值），不是更容易的中间目标。
Mtrya 给出的备选方向：(ii) 只做平均型（除 o(N) 个例外偶数）的色散定理；(iii) 系统检索
Vaughan《The Hardy–Littlewood Method》色散章 / Gallagher–Montgomery 型不等式是否有可移植的逐点结果。

## 5. 我们已经完成的（可作为后续复用的资产）

- `B13StatementBridge.lean`：`statementTarget ⇔ PointConc frozenResidual ⇔ saving source`（kernel exit 0）；
- `B13PointTaskReal.lean`：`PointConc frozenResidual ⇔ saving source`（用已验收两个均值）；
- `B13EdgeCutoff.lean`：`n ≤ 2·edge n ⇒ C = 0`（所有 n ≤ 2^64 都是死区）；
- `B13CrtCount2.lean`：区间内两两同余集合的计数上界 `(b−a)/L + 1`；
- `B13CrtTwoSided.lean`：同余类在 `[a,b)` 内的精确计数 `(b−1−t₀)/L + 1`（t₀ 为 [a,a+L) 内代表元）；
- 数值工具：`b13_far_probe.py`（CRT 闭式，300/300 校验）、`b13_inside_probe.py`、
  `b13_coef_probe.py`、`b13_synthetic_edge_probe.py`。

## 6. 还缺的一件事（唯一缺口）

`‖Jdeep n (τ₁ n) (τ₃ n)‖ = o(n)` 的逐点双线性振荡估计（或等价的位移界）。
任何拿到它的人，用 `B13StatementBridge.statementTarget_of_saving_source`
（外加已验收的 `B13MeanTransfer.short_window`/`dyadic`）一步即可组装本题。
