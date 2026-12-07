# b13 point-concentration: exact reduction and what remains

Task: `L-goldbach-b13-residual-point-concentration` (desk, 459 points at claim time).
Frozen statement: `lean/Conjectures/Goldbach/B13ResidualPointConcentration.lean`,
module `Conjectures.Goldbach.B13ResidualPointConcentration`, imports `[]`,
track `signed-factor-windows`.  10,611 characters, 88 `let`s, target
`∀ e > 0, ∃ N, ∀ n ≥ N, Even n → energy n ≤ mean n n.sqrt + e`.

## 1. Verified reduction chain (all kernel-checked, no axioms added)

| fact | declaration | file |
| --- | --- | --- |
| statement ↔ point concentration of the frozen residual | `B13Bridge.statementTarget_iff_pointConc` | `B13StatementBridge.lean` |
| statement ↔ saving of the analytic source | `B13Bridge.statementTarget_iff_saving_source` | `B13StatementBridge.lean` |
| mean hypothesis is discharged (two accepted means) | `B13TaskDisplacement.energyMeanSmall_frozenResidual` | `B13TaskDisplacement.lean` |
| displacement + mean ⇒ saving | `GoldbachB13Energy.saving_of_energy_mean_of_displacement` | `B13DisplacementEnergy.lean` |
| **final conditional form** | `B13TaskDisplacement.statementTarget_of_displacement_only` | `B13TaskDisplacement.lean` |

So the entire task reduces to the single estimate

`DisplacementSmall (B13WindowDelivery.frozenResidual)`:
`∀ ε > 0, ∃ N, ∀ n ≥ N, Even n → ∀ j ≤ √n, ‖frozenResidual n − frozenResidual (n+2j)‖ ≤ ε·n`,

which by discussion #7253/#7344 is equivalent in strength to the pointwise
bound itself (the desk's own accepted material proves the 30-step `distance`
chain, the two window means, and nothing about the four frozen parts).

## 2. Counting toolkit (verified)

* `GoldbachB13Crt.card_le_of_pairwise_modEq` — pairwise congruent points in `[a,b)`.
* `B13CrtTwoSided.card_filter_modEq_eq` — exact count `(b-1-t₀)/L + 1`.
* `B13CrtCount3.card_filter_modEq_le` — upper bound `(b-a)/L + 1`.
* `B13FarCountHit.card_hit_le_one` — `lcm g h > n-1` ⇒ each row's count is ≤ 1.
* `B13RowDisplacement.int_displacement_le_one` — per-row count moves by ≤ 1.
* `B13XDrift.{InX_drift_left,InX_drift_right}` and `Xf_mono_{U,B1,Lcap}` — row-set structure.
* `B13XDriftCount.drift_card_le` — quantitative drift
  `|X(n+2j) \ X n| ≤ (B1(n+2j)-B1 n)·n + (B1(n+2j)-U(n+2j))·2j`.
* `B13SavingClosure.*` and `B13SavingAdd.card_le_of_forall_mem_le` — saving glue.

## 3. Why the remaining estimate is not a Lean-effort gap

Nothing in the desk pool or in `verified-imports.json` proves saving of any of
the four frozen parts or of `source`.  Every standard route is short:

* L²/Cauchy–Schwarz: both factors have ℓ² norm `n^{1/2+o(1)}`, giving only `O(n polylog)`.
* pointwise exponential sums: need GRH-strength cancellation, unavailable.
* per-`m` splitting with `|K_n(m)| ≤ 1/(π|m|)`: the harmonic sum over `m` loses `log² n`.
* DFI/Kloosterman on the thin band: published bounds give `n^{1.027+ε}` per dyadic block,
  while the Erdős–Turán trade-off needs `K ≳ n^{0.24}`; the missing gap is `n^{0.03+ε}`.
* the `C ≡ 0` regime (`n ≤ 2^64`) means numerics never probe the nondegenerate range.

This matches the discussion conclusion: the task is the core of the B13 paper and
needs new bilinear-fraction input, not more formalization.

## 4. Reproduction

```
cd D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens\lean
lake build Conjectures.Goldbach.B13TaskDisplacement   # the full chain
lake build Conjectures.Goldbach.B13XDriftCount        # drift bound
lake build Conjectures.Goldbach.B13FarCountHit        # C <= 1
```
Guard sanity: every file in `artifacts/b13/` passes the desk static guards
(imports at top, no forbidden tokens, `set_option` allowlist).

## 5. Status

Honest status: submission is blocked on the analytic displacement estimate.
The verified material above is the maximal reduction we can state without it;
the lease is kept, the task is never claimed-and-released, and no fabrication is
involved.

## 26. DFI 1997 代入核算（2026-12-03，公式经 PDF 第 2 页图像逐字核对）

文献：W. Duke, J. Friedlander, H. Iwaniec, *Bilinear forms with Kloosterman fractions*,
Invent. math. 128 (1997) 23–43。归档 `reference/DFI-1997-bilinear-Kloosterman.pdf`
（文本 `.txt`、第 2/3/8 页渲染 `DFI-1997-page{2,3,8}.png`、脚本 `extract_pdf.py`）。

精确公式（`‖·‖` 为 ℓ² 范数）：

- (1.3) 平凡界：`|B(M,N)| ≤ 2‖α‖‖β‖(MN)^{1/2}`；
- (1.4) Thm 1：`B ≪ ‖α‖‖β‖ { (M+N)^{1/2} + (1 + a/(MN))^{1/2} min(M,N) } (MN)^ε`；
- (1.5) Thm 2：`B ≪ ‖α‖‖β‖ (a+MN)^{3/8} (M+N)^{11/48+ε}`；
- (1.6) Thm 3（统一形式）：`B ≪ ‖α‖‖β‖ (a+MN)^{14/29} (M+N)^{1/58+ε}`；
- (2.20) 猜想（可达强度）：`B ≪ ‖α‖‖β‖ (M+N)^{1/2} (aMN)^ε`。

**更正**：早先文本抽取把 (1.4) 记成 `(1+aMN)^{1/2}`，实为 `(1 + a/(MN))^{1/2}`（分母）。

我们的参数：`g = M = n^{0.665}`、`h = N = n^{0.516}`（`MN = n^{1.181}`、`‖α‖‖β‖ = n^{0.590}`）、
`a = k·n`，`k ≤ K = n^{0.24}`；逐项代入：

| 界 | 指数 | 说明 |
|---|---|---|
| (1.3) 平凡 | `n^{1.181}` | 2·(MN)^{1/2}·(MN)^{1/2} |
| (1.4)，k=1 | `n^{1.0155}` | 主项 `(a/MN)^{1/2}N = n^{-0.0002}·N` |
| (1.4)，k=n^{0.24} | `n^{1.1355}` | `k^{1/2}` 因子 |
| (1.5) | `n^{1.207}` | 劣于平凡（a ≫ MN 超出其适用域） |
| (1.6) | `n^{1.2005}` | 统一形式，非逐点最优 |
| (2.20) 猜想 | `n^{0.923}` | **这才是能收口的强度** |

关键更正：DFI **并非"尾段才失效"——从 k=1 起就不够**（差 `n^{0.0155}`），随 k 增大到 `n^{0.135}`。
我们的和带核 Fourier 系数 `c_k ~ 1/k`：若每项 `≪ n^{0.923}`，则 `Σ_{k≤K} |c_k| n^{0.923} ≪ n^{0.923} log n = o(n)` ✓；
而 DFI 的 `k^{1/2} n^{1.0155}` 加权后是 `n^{1.135}` ✗。所以收口所需正是一条 (2.20) 级别的双线性和估计。

**状态**：b13 租约继续持有；此路依赖 (2.20) 型未证猜想，短期不可达，如实记录。
