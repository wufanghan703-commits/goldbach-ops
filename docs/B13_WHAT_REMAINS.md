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
cd D:\CR400BF-5033\goldbach-env\gb-mertens\lean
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

## 26. DFI 1997 代入核算（2026-12-03）

文献：W. Duke, J. Friedlander, H. Iwaniec, *Bilinear forms with Kloosterman fractions*,
Invent. math. 128 (1997) 23–43。归档 `reference/DFI-1997-bilinear-Kloosterman.pdf`
（文本抽取 `.txt`，脚本 `extract_pdf.py`）。

B13 讨论区引用的 `n^{1.027+ε}` 界正出自此文。我们需要的和是

  S_k(n) = Σ_{g,h} α_g β_h · e(k·n·ḡ/h),   a := k·n,

其中 `g ∈ (n^{0.484}, n^{0.665}]`、`h ∈ (n^{0.496}, 2n^{0.516}]`、`gh > 2n^{1.0004}`、`k ≤ K ≈ n^{0.24}`。

论文主界（`‖α‖,‖β‖` 为 ℓ² 范数）：

- Thm 2：`B(M,N) ≪ ‖α‖‖β‖ (a+MN)^{3/8} (M+N)^{11/48+ε}`；
- Thm 3：`B(M,N) ≪ ‖α‖‖β‖ (a+MN)^{14/29} (M+N)^{1/58+ε}`；
- 光滑权推论：带满足 `F^{(j,k)} ≪ η^{j+k} m^{-j} n^{-k}` 的光滑权时，右端乘 `η²`；
- Thm H：hermitian 型同样成立；
- (2.20) 猜想（可达强度）：`B ≪ ‖α‖‖β‖ (M+N)^{1/2} (aMN)^ε`，论文自述“out of reach of present methods”。

取最坏情形 `M = n^{0.665}`、`N = n^{0.516}`（`MN = n^{1.181}`，`‖α‖‖β‖ ≈ n^{0.590}`），
Thm 3 的指数为

  0.590 + (14/29)·(1 + log_n k) + (1/58)·0.665.

- `k = 1`（`a = n`）：指数 ≈ 1.08 < 1.181（略优于平凡）；
- `k = n^{0.24}`（`a = n^{1.24}`）：指数 ≈ 1.20 > 1.181（**劣于平凡界**）；
- 临界点：`(14/29)(1+log_n k) + 0.0115 + 0.590 = 1.181` ⇒ `log_n k ≈ 0.181`。

即只有 `k ≲ n^{0.18}` 的块能拿到非平凡界，而 `K ≈ n^{0.24}` 的尾段连平凡都压不住；
逐 `k` 求和后离 `o(n)` 差的是 `n` 的正幂次。结论：

1. 此文是 `n^{1.027}` 界的确切来源，但适用条件是 `a ≪ MN`，我们的 `a = k·n ≫ MN`；
2. 即使最好情形也远达不到 `o(n)/K`；
3. 真正需要的正是 (2.20) 那种强度（`(M+N)^{1/2}`），目前公开方法不可及；
4. 唯一未被讨论区排除的路线：对 `k` 做二阶矩（Cauchy–Schwarz）
   `|Σ_k c_k S_k|² ≤ (Σ|c_k|²)(Σ_k |S_k|²)`，再用论文 §2/§3 的二阶矩（Thm 5/6♭）型大筛。
   障碍：非对角项 `h ≠ h'` 的几何和只有 `min(K, 1/‖n(ḡ/h − ḡ'/h')‖)`，
   而 `hh' ≤ 4n^{1.032}` 给出频率差下界 `(1/4)n^{−1.032}`，得上界 `≤ 4n^{1.032} ≫ K`，
   需要更强平均，暂未解决。

**状态**：`a ≫ MN` 的尾段目前没有可用工具；b13 租约继续持有，不释放。
