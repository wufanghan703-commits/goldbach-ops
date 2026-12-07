# b13 point concentration: the exact open estimate (hand-off note)

Status: the desk task `L-goldbach-b13-residual-point-concentration` is **reduced, in
both directions and fully machine-checked**, to the single analytic estimate below.
Everything else is proved; what remains is a research-level bilinear Kloosterman
bound, not a formalization task.

## The target

`B13Bridge.statementTarget` (verbatim replay of the desk statement, 9,579 chars,
checked in `docs/B13_POINT_FINAL_REDUCTION.md` section 7).

## Verified reduction chain

```
statementTarget
  <-> PointConc B13WindowDelivery.frozenResidual        (B13StatementBridge.lean)
  <-> B13MeanTransfer.saving B13EarlyTransfer.source    (B13PointTaskReal.lean)
  <-> DisplacementSmall frozenResidual                  (B13TaskDisplacement.lean)
  <-> DisplacementSmall B13EarlyTransfer.source         (B13DisplacementTransfer.lean)
```

where

* `saving f := forall e > 0, exists N, forall n >= N, Even n -> ||f n|| <= e * n` (desk definition);
* `PointConc f := forall e > 0, exists N, forall n >= N, Even n -> (||f n|| / n)^2 <= mean f n (sqrt n) + e`;
* `DisplacementSmall f := forall e > 0, exists N, forall n >= N, Even n -> forall j <= sqrt n, ||f n - f (n + 2*j)|| <= e * n`.

The forward direction uses the two already-accepted mean theorems
(`B13MeanTransfer.short_window`, `B13MeanTransfer.dyadic`); the backward direction
is a triangle inequality (`j <= sqrt n` gives `2j <= n`).

## The single missing estimate

```
forall e > 0, exists N, forall n >= N, Even n, forall j <= sqrt n,
    || frozenResidual n - frozenResidual (n + 2*j) || <= e * n
```

equivalently for the analytic object
`B13EarlyTransfer.source n = mixedIntegral n (bandCoefficient n (cutoffB n) (upperCut n) Lambda)`.

## Why it is hard (parameters and published bounds)

For the source, the relevant sum is a double sum over `g` in `(n^0.484, n^0.665]`
and `h` in `(n^0.496, 2 n^0.516]` of Fourier coefficients times
`e(k * n * inverse(g) / h)`, with `k <= K = n^0.24` (Fourier coefficients of the
band weight), so the DFI parameters are

* `M ~ n^0.665`, `N ~ n^0.516`, `a = k * n` (so `a` is comparable to `M*N`);
* `||alpha|| ||beta|| ~ n^0.590`.

Bounds from Duke-Friedlander-Iwaniec, Invent. Math. 128 (1997):

| bound | value at our parameters |
| --- | --- |
| trivial | `n^1.181` |
| (1.4), k = 1 | `n^1.0155` |
| (1.4), k = n^0.24 | `n^1.1355` |
| (1.5) | `n^1.207` (worse than trivial) |
| (1.6) | `n^1.2005` |
| conjectured (2.20) | `n^0.923` |

The conjectural shape would suffice (`sum_k |c_k| n^0.923 = o(n)`), but no proved
bound does. The 2026 preprint arXiv:2601.00292 improves the *balanced* case
(`a ~ M`) and v3 states `X^{1/16-eps}`; its hypotheses (`a << X^{1/10}`,
balanced ranges) do not apply here, and v2 of the same preprint was withdrawn for
a missing `L^2` factor, so it must be treated with care.

## What is already proved unconditionally

* the exact count of the windowed divisibility set:
  `C(n,g,h) = (n - 2*edge)/lcm(g,h) + O(1)`, with `edge = floor(n^(63/64))`
  (`B13CrtGeneral.lean`, `B13CrtExist.lean`, `B13CrtWindowHit.lean`,
  `B13CrtPeriod.lean`, `B13CrtLower.lean`, `B13CrtDeviation.lean`);
* the window is empty (`C = 0`) for `n <= 2^64`, so all numerically accessible
  ranges are trivial (`B13EdgeCutoff.lean`);
* the shape bridges `C` between the frozen statement and `Ico` windows
  (`B13CrtShape.lean`);
* row/weight drift bounds (`B13XDrift.lean`, `B13XDriftCount.lean`,
  `B13XCard.lean`, `B13WeightDrift.lean`, `B13WeightDrift3.lean`,
  `B13FPrimeDrift.lean`);
* the per-row displacement `|C(n+2j) - C(n)| <= 1` (`B13RowDisplacement.lean`);
* the black-box interface: any proof of `KloostermanInput`, or of a power saving
  `C * n^(1-delta)` with `delta > 0` for the source displacement, yields the desk
  target (`B13BlackBoxInterface.lean`).

## How to hand off

1. prove `DisplacementSmall B13EarlyTransfer.source` (or the four-parts version);
2. `exact statementTarget_of_kloostermanInput h` (or `statementTarget_of_power_saving`);
3. the resulting file imports only `Conjectures.Goldbach.B13BlackBoxInterface`
   (which is Mathlib + the accepted B13 modules) and is submission-ready after the
   desk static-guard audit.

Reproduction: `lake build Conjectures.Goldbach.B13BlackBoxInterface` in the pinned
environment (Lean 4.36.0, Mathlib `fc4f59e5`).

## 附：支持对数损耗的自动化接口（2026-12-03 追加）

`B13BlackBoxInterface.statementTarget_of_power_saving_log`（已 kernel 验证）表明：只要有人证明对某个 `δ > 0`、`k ≥ 1` 成立

```
∀ ε > 0, ∃ N, ∀ n ≥ N, Even n → ∀ j ≤ n.sqrt,
  ‖source (n+2j) − source n‖ ≤ ε · n · (log n)^k
```

的**对数损耗版**（`C·n^{1−δ}·(log n)^k` 直接可推目标），即可 `exact statementTarget_of_kloosterman_input` 收尾——这覆盖了文献中常见的 `n^{1−δ}(log n)^k` 型估计，不再要求干净的 `o(n)` 形式。

## 附：source 的显式结构（2026-12-03 夜核对定义后补）

从 `B13BilateralVaughanReduction.lean` 逐字取出（行号见该文件）：

- `phase x = exp(2πix·I)`；`plainPolynomial n a t = Σ_{m≤n} a_m e(mt)`；
- `wide n B H = ⋃_{q≤B, (a,q)=1} {t : |t − a/q| ≤ H/(q n)}`，`H = cutoffH n = 256·⌊n^{1/3}⌋·log₂(n+2)²`，`B = cutoffB n = ⌊n^{1/3}⌋`，故 `|wide| ≲ n^{−1/3} log³ n`；
- `lowBandCoefficient U B m = Σ_{a|m, U<a≤B, U<m/a} lowMoebiusWeight(U,a)·Λ(m/a)`，`U = cutoffU n = ⌊n^{1/16}⌋`，`B = lowCut n = ⌊n^{1/4}⌋`；
- `lowCoefficients n m = lowBandCoefficient (cutoffU n) (lowCut n) m`，**支撑 m ≤ n（因为 a ≤ n^{1/4}、b = m/a 可取到 n/a）**；
- `bandCoefficient n lo hi w m = Σ_{a|m, lo<a≤hi, U<m/a} (Σ_{d|a, U<d} μ(d))·w(m/a)`，`lo = n^{1/3}`，`hi = upperCut n = ⌊n^{2/3}⌋`，故 m ∈ (n^{1/3}, n]；
- `source n = ∫_{[0,1] ∩ wideᶜ} P_low(t)·P_band(t)·e(−nt) dt`。

推论（解释为什么没有"小支撑"捷径）：把指示函数换成 1，则

`∫₀¹ P_low P_band e(−nt) = Σ_{m₁+m₂=n} low(m₁)·band(m₂)`，

其中 m₁ 可到 n 量级、m₂ ∈ (n^{1/3}, n]，项数 ~n、每项 ≲ τ(m₁)τ(m₂)log²n——**没有小支撑**；
`wide` 部分又被 `|wide| ≈ n^{−1/3}log³` 与 `‖P_low‖_∞ ≈ n log n`、`‖P_band‖_∞ ≈ n log n` 卡住，
粗界只能到 `n^{5/3}` 甚至更差。真正要做的是 `Σ_{ab+cd=n}` 的带 μ/Λ 权四变量计数
（`a ≤ n^{1/4}`, `c ∈ (n^{1/3}, n^{2/3}]`），即 DFI/Kloosterman 双线性形式的对象——与 §2 的结论一致。

## 附：2026-12-03 夜文献侦察（候选线索，未验证适用性）

- **Thomas Wright, "Trilinear Kloosterman fractions I: partially fixed moduli and unbalanced convolutions", [arXiv:2604.25177](https://arxiv.org/abs/2604.25177) (v2, 2026-08-07)**：
  改进 Fouvry–Radziwiłł 的"不平衡卷积"界：对 `m∼M, n∼N` 的序列 `(α_m),(β_n)`（`β` 对小模数等分布），
  `Σ_{q∼Q} |Σ_{mn≡a (q)} α_m β_n − (1/φ(q))Σ_{(mn,q)=1} α_m β_n| ≪ X/log^A X`，
  条件 `exp((log x)^ε) ≤ N ≤ Q^{−11/12} X^{17/36−ε}`、`Q ≤ X^{1/2+1/66−δ}`，另在 `Q ≤ X^{45/89−ε}` 时有更宽的 `N` 范围；
  技术核心是"分母带固定因子"时的 Bettin–Chandee 三线 Kloosterman 分数改进。**待核对**：我们的是加性卷积 `Σ_{ab+cd=n}` 经 Poisson 化后的分数形式 `e(k·n·ḡ/h)`（分子含固定 n），需确认其"固定分母因子"改进是否覆盖 `h ∈ (n^{1/16}, n^{33/64}]`、`k ≤ n^{0.24}`、`M≈n^{0.665}`、`N≈n^{0.516}` 的参数区。
- **Zenodo 22260541 "Paper I AM-TRD NonLocal Theorem"** 引 Wright 的"near-diagonal shell"控制；若其 Theorem 1.1 的非局部估计恰是我们需要的形状，可作为第二条线。
- 已核对**不适用**的：arXiv:2601.00292（Dong–Robles–Zeindler，平衡情形 `a∼M`，我们 `a=k·n`；v2 曾因漏 `L²` 因子撤稿）；DFI 1997 (1.4)/(1.6) 的 `n^{1.02}`–`n^{1.20}`；DFI Thm 2 的 `N>M^{5/6}` 条件。

## 附：全站模块审计（2026-12-03 夜，负结果）

- 对本地全部 `Conjectures/Goldbach/B13*.lean` 做正则检索：字符串 `saving source` / `saving B13EarlyTransfer.source` 只出现在**我们自己的**三个文件（`B13PointTaskReal.lean`、`B13StatementBridge.lean`、`B13TaskDisplacement.lean`），没有任何已验收模块证明之；`mixedIntegral` 仅在 `B13BilateralVaughanReduction.lean`（定义 + 11 处使用）与 `B13ResidualShortWindowConcentration.lean`（1 处 `change`）出现。
- 拉取 `https://www.goldbach.tech/verified-imports.json`（6,637 模块）按 `kloosterman|bilinear|large.?sieve|exponential.?sum|weyl|vinogradov|fourier|reciprocal` 检索，命中 28 个：
  · `MinorBilinearSplit`、`ReciprocalChordSum`、`FrontierType2B1B1BilinearExpansion` 都是**任务 statement 存根**（6–9 KB，只有一个 `theorem` 命题，无证明），不可作为限界工具；
  · `AnalyticLargeSieve`/`FiniteLargeSieve`/`SelbergSharpLargeSieve`/`SharpMultiplicativeLargeSieve` 是通用大筛（可作辅助，但对窄带 `Σ_{g,h} α_g β_h e(knḡ/h)` 给不出 `n^{1−δ}`）；
  · `VinogradovPolylogMinorSaving`、`Type2FixedTargetReciprocalError` 是别的任务的大证明件，形状不匹配（前者 minor-arc 的 Vinogradov 型节省，后者固定 target 的倒数误差）。
- 结论：全站已验收模块中**不存在**可直接导入的 `saving source` 或等价的窄带双线型界；缺口仍是开放解析问题。

## 附：任务元数据与冻结语句的结构注记（2026-12-03 夜）

- `research/gaps.json` 中本条：`role = "lemma"`、`depends_on = []`、`imports = []`、`track = "signed-factor-windows"`、`route_source = "signed-factor-windows"`、`file = lean/Conjectures/Goldbach/B13ResidualPointConcentration.lean`、`module = Conjectures.Goldbach.B13ResidualPointConcentration`。即：**没有前置任务可借力**，必须一次性给完整证明。
- 冻结语句尾部（与 `B13Bridge.statementTarget` 已核对一致）的关键结构：
  · `farCount` 内部有截断 `if g ≤ ⌊n^{217/512}⌋ then 0 else C n g h − gcd(g,h)·n/(gh)`，并有 `diagonal n g h`（`|g−h| ≤ n^{2/5}`）时置 0 —— 即冻结残差**只统计 g > n^{217/512}、非近对角、gcd(g,h)∣n、且 gh > narrowProduct 的长左行**；
  · `outsideLow` 用 `lowExteriorWindow`、`outsideHigh` 用 `integral n (u i) (vh j) (K n / j.2.2)`，二者都带 `clipTarget`（`gcd(step,n) ≤ n^{1/2048}`）与 `clipSquare`（`squareFree`）过滤；
  · `residual = (farCount + insideHigh) + (outsideLow + outsideHigh)`，`energy = (‖residual‖/n)²`，`mean` 是 √n 窗平均；目标 `energy n ≤ mean n n.sqrt + e`。
- 这解释了为什么"直接放缩"不可行：截断、对角排除、clip 过滤都是把某个 Weil/深层弧求和**已经算完**的残差，剩下的正是这些残差的和为 o(n)。

## 附：下一步攻击路线（修正版，2026-12-03 夜）

- **数值探针在真实区间无效**：`n ≤ 2^64` 时 `C ≡ 0`，`farCount = −n·T(n)`（`T = Σ w·mh/L`）；`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env13\disp_probe.py` 实测 n=200000、j∈{1,10,100}：`|farCount(n+2j) − farCount(n)|/n = 5.98e-2, 6.54e-3, 1.41e-1` —— 这些"位移"全部来自退化区里 `T(n)` 随行集合的变化，**不能外推到 n > 2^64 的真区间**。所以位移估计必须纯解析/组合证明，不能靠数值筛选哪一件最硬。
- 四件拆分（`displacementSmall_frozen_of_parts` 已形式化）：`farCount` 有积木 `InX_drift_left/right`、`drift_card_le`、`C_le_one_window`、`abs_FPrime_sub_le`、`muWeight_drift`、`rowWeight_drift`，但行集合漂移粗界 O(n)（`B1(m)−B1(n)` 每步 ≤1 乘 n 不省），要压到 o(n) 需更细的 `u > Lcap ∧ u ≤ n` 联动分析；三个积分项（`insideHigh`/`outsideLow`/`outsideHigh`）的位移是振荡积分对参数 n 的导数问题，对应 desk 的 distance 链，难度集中在"√n 窗口内变化率"。


## 行集漂移工具链（2026-12-03 晚，全部 kernel 验证）

新增的无条件结果（rtifacts/b13/B13XDrift*.lean）：

- Xf 参数单调性：U' ≤ U, B1 ≤ B1', Lcap' ≤ Lcap ⇒ Xf U B1 Lcap n ⊆ Xf U' B1' Lcap' n（Xf_mono_params）。
- 差集嵌入：Xf m \ Xf n ⊆ (Xf m).filter (i.1 ≤ U n ∨ i.1*i.2 ≤ Lcap n ∨ B1 n < i.1 ∨ n < i.1*i.2)（Xf_sdiff_subset_filter）。
- 四类行数界（B13XDriftCard）：
  |{B1 n < i.1}| ≤ (B1 m − B1 n)·m/(U m+1)，
  |{i.1 ≤ U n}| ≤ (U n − U m)·m/(U m+1)，
  |{i.1·i.2 ≤ Lcap n}| ≤ (B1 m − U m)·(Lcap n/(U m+1))，
  |{n < i.1·i.2}| ≤ (B1 m − U m)·(m − n)。
- 总漂移界（B13XDriftTotal）：上四式相加；另有 Xf_sdiff_card_le_swap、Xf_symm_card_le（ops 提交 96510ba、d5445d5）。

**用途与限制**：这些只控制索引集 Xf 的行数变化。要把它们变成 arCount 的位移估计，还需要行权重 w n i 的 
^{o(1)} 型界（|muWeight| ≤ τ(i.1)、|FPrime| ≤ τ(i.2)·log i.2，而 Mathlib 里只有平凡的 τ(m) ≤ m）；因此离散部分的 
^{3/4+o(1)} 位移界目前是**纸面推导**，未形式化。解析核心（三件积分项的位移）完全不受这些工具影响，仍是 DisplacementSmall frozenResidual 的实质内容。
## 2026-12-04 夜间：最终接口（锚定均方位移）

`Conjectures/Goldbach/B13AnchoredFinal.lean`（ops `5c0237f`，`lake build` exit 0）给出：

```lean
theorem B13Anchored.statementTarget_of_anchoredD
    (hD : ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → B13Anchored.Df frozenResidual n n.sqrt ≤ δ) :
    B13Bridge.statementTarget
```

- `Df f n H = (Σ_{j≤H} (‖f n − f(n+2j)‖/n)²)/(H+1)` 是"固定起点窗口均方"；
- 均值前提已由 `B13PointTask.windowMeanSmall_frozenResidual`（已验收短窗/长窗均值）经 `meanf_bridge` 消掉，不再是假设；
- `energy_le : (‖f n‖/n)² ≤ 2·Df + 18·meanf` 是核心估计。

**结论**：整题只剩一个外部输入 `Df(frozenResidual, n, √n) = o(1)`；它弱于 `DisplacementSmall`（逐点），仍属窄带三线 Kloosterman 等分布缺口。
### 更正（2026-12-05 00:30）：Df 与目标同强度

新增已验证 `B13AnchoredEquiv.Df_le : Df f n H ≤ 18·meanf f n H + 2·(‖f n‖/n)²`（`lake build` exit 0）。
与 `energy_le : (‖f n‖/n)² ≤ 2·Df + 18·meanf` 合起来，在 `meanf → 0`（已验收短窗/长窗定理保证）下：

`Df → 0` ⟺ `(‖f n‖/n)² → 0`。

所以 `Df` 并非"严格更弱"的充分条件，而是与目标等价的窗口均方形式（弱于逐点一致的 `DisplacementSmall`，但同强度于 `frozenResidual = o(n)`）。此前的"严格更弱"表述作废。
## 2026-12-05 凌晨：锚定接口收尾清单

新增两条已验证不等式（`artifacts/b13/B13AnchoredEquiv.lean`，`lake build` exit 0）：

- `B13Anchored.energy_le : (‖f n‖/n)² ≤ 2·Df f n H + 18·meanf f n H`
- `B13Anchored.Df_le : Df f n H ≤ 18·meanf f n H + 2·(‖f n‖/n)²`

以及最终接口 `B13Anchored.statementTarget_of_anchoredD`（`B13AnchoredFinal.lean`）：
`Df(frozenResidual, n, √n) = o(1)` ⇒ `statementTarget`，其中均值前提由已验收 `windowMeanSmall_frozenResidual` 给出。

`Df` 的定义（`B13AnchoredMean.lean`）：`Df f n H = (Σ_{j≤H} (‖f n − f(n+2j)‖/n)²)/(H+1)`。
## 2026-12-05 03:00：Df 的展开与"窗口平均"形式（纸面）

记 `u = f n`、`a = ‖u‖/n`、`f_j = f(n+2j)`、`g = ‖avg_j f_j‖/n`、`d = Df(f,n,H)/n²`、`e = meanf/n²`。展开

`d = e − 2·Re⟨u, avg⟩/n² + a²`，故 `a² ≤ d + 2·a·g`，从而 `a ≤ g + sqrt(d + g²)`。

- 若 `d → 0` 且 `g → 0`，则 `a → 0`（目标）；
- 反之目标成立时由 `d ≤ 2(e + a²)` 得 `d → 0`。

即**"窗口平均位移 `g → 0` + 均方能量小"也是目标的充分条件**，且可能比逐点 `DisplacementSmall` 更弱；`g → 0` 是 `Σ_{j≤√n} f(n+2j) = o(n√n)` 型的平均抵消估计——与 `Df` 是同一数学缺口的不同投影（纸面推导，尚未形式化）。
## Ramanujan 反演后的精确剩余（2026-12-05）

设 `A = lcm(g,h)`，`c_f(x) = Σ_{(r,f)=1} e(rx/f)`。fifth 会话的平滑截断权 `W_{Y,Z}`（`Y=n^{δ/4}`, `Z=n^{δ/2}`）给出

`farCount(n) = S_full(n) − S_tail(n) + O(n^{1−δ/4+ε} + n^{1−δ/2+ε} + n^{63/64+ε})`

其中 `S_full = Σ_{b,q} w·Σ_{f|A} c_f(x)`、`S_tail = Σ_{b,q} w·Σ_{f|A, fh>n^{1−δ}} c_f(x)·(1−W)`。

- `S_full` 是"完整除子和"，`x = 0` 情形已在 Lean 核验（`B13Ramanujan.lean`：`Σ_{f|A} φ(f) = A`、字面 `Σ_{(r,f)=1} 1 = φ(f)`，ops `7785dce`）。
- `S_tail` 的 `1−W` 在 `fh>n^{1−δ}` 上非负，是带 Ramanujan 和符号的加权和；它正是窄带三线 Kloosterman 型估计（已发表最强 `n^{1.18}`–`n^{1.27}`，需 `< 1`），即 `DisplacementSmall` 的同一缺口。
- 结论：本路线无法用初等变换消去 `S_tail`；可形式化的只剩 `S_full` 的一般 `x` 情形（`c_f(x) = Σ_{d|(f,x)} d·μ(f/d)`）。

## 乘法大筛归约（第六份会话，2026-12-05）

合并 `c,v` 后 `β_m(t)=Σ_{cv=m} α_c c^{it} W_{Y,Z}(v)`，`|β_m|≪n^ε`；对 `f≍F` 用两次乘法大筛，块界 `≪ n^ε/(kF)·√((F²+Q)Q(F²+M)M)`，在 `F≫n^{13/32}`、`Q,M≪F²` 时化为 `≪ n^ε F/k·√(n/D)`。
- 结论：所有 `F ≤ n^{1/2−η}` 的块合计 `O(n^{1−η+ε})`；`F² ≤ D n^{1−2η}` 有幂节省。
- 剩余：`F² > D n^{1−2η}` 的块（`D=1, F≍√n` 时大筛只给 `n^{1+o(1)}`）——仍是 `S_tail`/`DisplacementSmall` 缺口，未闭合、未 Lean 核验。
