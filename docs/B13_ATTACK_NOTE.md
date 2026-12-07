# b13 任务攻坚笔记（`L-goldbach-b13-residual-point-concentration`）

> 记录时间：2026-12-02 03:55（Asia/Shanghai）。租约在 `goldbach/L-goldbach-b13-residual-point-concentration/e04eb251`（`gb-mertens`）。

## 1. 冻结命题

desk 的冻结语句 10,611 字符，是数学文言（非严格编码题）的自动生成版本：

```
let E      := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
let S      := fun (n : ℕ) (u : ℕ → ℝ) (t : ℝ) => ∑ k ∈ range (n+1), (u k : ℂ) * E (k * t)
let Q      := fun n => (Nat.log 2 (n+2))^2
let Q₁     := fun n => ⌊(n:ℝ)^(1/3)⌋₊
let H      := fun n => 256 * Q₁ n * Q n
let wideArcs := fun n => {t | ∃ q a, 1 ≤ q ∧ q ≤ Q₁ n ∧ a ≤ q ∧ Nat.Coprime a q ∧ |t - a/q| ≤ H n/(q*n)}
let Λ      := ArithmeticFunction.vonMangoldt
let μ      := fun d => (ArithmeticFunction.moebius d : ℝ)
...（78 个 let，完整副本见 artifacts/B13Defs.lean）
let residual := fun n => (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)
let energy   := fun n => (‖residual n‖ / (n:ℝ))^2
let mean     := fun (n H : ℕ) => (∑ j ∈ range (H+1), energy (n + 2*j)) / ((H+1 : ℕ) : ℝ)
theorem : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → energy n ≤ mean n n.sqrt + e
```

数学含义：把“偶数 n 的哥德巴赫偏差”写成圆法残项 `residual n`，要求其平方能量
`(‖residual n‖/n)²` 被 `√n` 窗口均值加任意小量控制 —— 即残项是 `o(n)` 且能量不集中在单点。

## 2. 已完成的形式化（13 个模块，全部 kernel 通过）

| 模块 | 内容 | 耗时 | 状态 |
|---|---|---|---|
| `B13Defs.lean` | 78 个 `noncomputable def`（冻结语句的逐字展开）+ `target` | 216.8 s | kernel ✅ |
| `B13Lemmas.lean` | `residual_def`、`norm_residual_le`、`energy_def`、`mean_def`、`mean_zero` 等 | 81.2 s | ✅ |
| `B13Goals.lean` | `target_of_residual_sublinear`、`residual_sublinear_of_components`、`target_of_component_sublinear` | 147.8 s | ✅ |
| `B13Count.lean` | `lcm_dvd_sub`、`divSet`、`gap_divSet`、`card_divSet_le` | 51.7 s | ✅ |
| `B13CountApply.lean` | `C_subset_divSet`、`C_le`、`gcd_mul_lcm_cast`、`gcd_mul_div_eq`、`C_sub_main_le_one` | 102.5 s | ✅ |
| `B13SizeBounds.lean` | `norm_ite_zero_le`、`norm_insideHigh_le`、`norm_outsideHigh_le` | 102.7 s | ✅ |
| `B13Kernel.lean` | `norm_E`（`‖E x‖ = 1`）、`norm_geo_le` | 144.8 s | ✅ |
| `B13Kernel2.lean` | `abs_ramp_le_half`、`abs_add_ramp_le`、`abs_symmetric_le` | 139.7 s | ✅ |
| `B13Scale.lean` | `card_Ioc_le`、`card_Icc_le`、`card_X_le` | 100.2 s | ✅ |
| `B13Compose.lean` | 四分量 `/4` 界 ⇒ `‖residual n‖ ≤ e·n` ⇒ `target` | 126.1 s | ✅ |
| `B13Mean.lean` | `energy_le_sum_range`、`energy_le_mul_mean`（点值 ≤ (H+1)·均值） | 97.3 s | ✅ |
| `B13Card.lean` | `card_divisorsAntidiagonal_le (m) : #(divisorsAntidiagonal m) ≤ m+1` | 136.9 s | ✅ |
| `B13FPrime.lean` | `‖FPrime P m‖ ≤ (m+1)·log m`（`FTerm` + 显式 `Classical.propDecidable` 实例才 defeq） | 138.4 s | ✅ |

仓库位置：`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens\lean\Conjectures\Goldbach\`，对应 ops-repo `artifacts/` 下的同名文件；ops-repo 提交 `5feb09b`（Mean）、`700341c`（Compose）、`4c8990a`（Scale）、`1f33430`（Kernel/Kernel2）。

## 3. 归约链（已验证）

```
target  ⟺  ∀ e>0, ∃ N, ∀ n≥N, Even n, ‖residual n‖ < e·n        （B13Goals.target_of_residual_sublinear）
residual n = farCount n + insideHigh n + outsideLow n + outsideHigh n
         ⇒ ‖residual n‖ ≤ ‖farCount n‖ + ‖insideHigh n‖ + ‖outsideLow n‖ + ‖outsideHigh n‖
         ⇒ 若四分量各 ≤ e·n/4，则 ‖residual n‖ ≤ e·n               （B13Compose）
```

所以**唯一剩余任务**：对四个分量分别证明 `‖·(n)‖ = o(n)`。

### 3.1 farCount（主项 + 计数）

```
farCount n = ∑_{i ∈ X n} ∑_{j ∈ longLow n}
   if lowKept ∧ gcd(g,h) ∣ n ∧ ¬(g·h ≤ narrowProduct) then
     if diagonal then 0
     else if g ≤ ⌊n^(217/512)⌋ then 0
     else (C n g h : ℂ) − (gcd·n/(g·h) : ℂ)
   else 0
```

其中 `C n g h = #{t ∈ Icc 1 (n−1) : g∣t ∧ h∣(n−t) ∧ edge n < t ∧ edge n < n−t}`，
`edge = ⌊n^{63/64}⌋`。

已证：`C ≤ n/lcm(g,h) + 1`（`B13CountApply.C_le`），且被加项就是 `C − gcd·n/(gh)`。
**关键困难**：`C` 的上界是 O(n/lcm)，而主项 `gcd·n/(gh) = n/lcm` 量级相同；`C − main`
不是 `o(1)` 逐项，必须靠**对 (g,h) 的权重求和相消**。`C_sub_main_le_one` 只给出逐项 ≤ 1 的
粗界，要得到 o(n) 需要对 `X n × longLow n` 上 `(C − main)` 的整体求和做真正的估计
（`C` 的分布 = 满足同余条件的 t 个数，误差项需大筛/Brun–Titchmarsh 型控制）。

### 3.2 insideHigh / outsideHigh（expanded 截断后的双线性型）

```
insideHigh n = ∑_{i ∈ X n} ∑_{j ∈ longHigh n}
   (if inside (keepSquare …) then w n i * ((−μ j.1) * FPrime (PR n) j.2.2) * symmetric n (u i) (vh j) (K n / j.2.2) else 0)
```

已证规模界：`‖insideHigh n‖ ≤ Σ_{i∈X', j∈longHigh'} ‖w n i‖·|μ j.1|·‖FPrime (PR n) j.2.2‖·‖symmetric‖`
（`B13SizeBounds.norm_insideHigh_le`），以及 `‖symmetric‖ ≤ 1`、`‖FPrime‖ ≤ (m+1)log m`（WIP）。
**困难**：`symmetric` 是 Morse 相位的指数和（差 `p` 的几何级数），其 `‖·‖ ≤ 1` 是平凡的（已证 `abs_symmetric_le`）；
真正的 o(n) 需要 `w`（Fourier 系数）与 `symmetric` 的**相互抵消**，即 Type-II 估计。

### 3.3 outsideLow（经典双线性）

已证 `‖outsideLow n‖ ≤ Σ_{u∈U, 1≤v≤n, outside型} ‖μ u‖·‖μ v‖·‖ramp/symmetric‖ · 1`
（`B13SizeBounds.norm_outsideLow_le`）。需要二维 Vaughan + Harman 的 `n^{7/12}` 分割。

## 4. 当前阻塞（`B13FPrime`）

`‖FPrime P m‖ ≤ (m+1)·log m` 本身是平凡界（Möbius 有界 + Λ ≤ log），但形式化时卡在
**Decidable 实例不匹配**：`FPrime` 的体由 desk 生成器写成
`@ite ℝ (P < x.2 ∧ x.2.Prime) (@instDecidableAnd … (Classical.propDecidable _)) (Λ x.2) 0`，
而手写转录使用 `x.2.decidablePrime`，两个 `ite` 因显式实例参数不同**不 defeq**，
导致 `abs_sum_le_sum_abs` 的逐项界无法套用。绕法：用 `Classical.propDecidable` 显式书写、
或把被加项抽成 `FTerm` 并用 `@[implemented_by]`/`rfl` 对齐——成本约 2–3 次 95 s 编译。
该引理本身不是关键路径（只是 `‖FPrime‖` 的粗界），已降级为 WIP。

## 5. 真正剩余的数学（为什么这不是“工程问题”）

四个分量全部是 **二维 Vaughan / Harman 型指数和**，对应 desk route `finite-rfc-third` 的
FR-9016–FR-9023（加权筛）。要完成它们需要：

1. **主项相消**（farCount）：把 `C n g h − gcd·n/(gh)` 的求和化为对 `(g,h)` 的
   Buchstab/加权筛主项，误差用 Brun–Titchmarsh 或大筛控制。desk 已有
   `FiniteWeightedSieveSupportedRegion` 的恒等式与 `GoldbachRichert.weighted_count_le`，
   但缺**下界筛的计数输入**。
2. **Type-II 估计**（insideHigh/outsideHigh）：`∑_{m~M, n~N} a_m b_n e(αmn)` 的
   `M N` 相消，需要 Harman 的 `n^{7/12}` 分割 + 大筛 + 平稳相位。
3. **截断参数核对**：`split = ⌊n^{7/12}⌋`、`K = ⌊n^{33/64}⌋`、`edge = ⌊n^{63/64}⌋`、
   `expandedCap = ⌊n^{511/768}⌋` 等参数是 desk 按 Harman 论文摘取的；本笔记未发现矛盾，
   但要逐项核对每个截断的误差阶（这本身是 1–2 天的工作）。

## 6. 结论

- 结构归约（target ⟺ 四分量 o(n)）与全部“簿记”引理已完成并 kernel 验证（12 个模块）。
- 要提交这个任务，缺的是上述三个解析估计，量级相当于**复现一篇二维 Vaughan/Harman 论文的
  主定理**；按 desk 自己的 `research/problems/goldbach/routes/finite-rfc-third/README.md`，
  这部分对应 FR-9016–FR-9023，尚未有人完成。
- 因此本任务的正确状态是：**研究级、未完成**；继续做的有价值方向是
  (a) 把 §5 的三个估计写成精确的 Lean 命题（已完成一半），
  (b) 在小范围（如 `n ≤ 10^12`）用计算验证 `energy` 的数值行为，寻找反例或结构线索，
  (c) 与 desk 讨论该题是否参数生成有误（例如 `mean n n.sqrt` 的 `√n` 窗口与 `H = 256 Q₁ Q` 的尺度差异）。
