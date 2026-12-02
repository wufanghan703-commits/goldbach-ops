# b13 point task — complete reduction chain (2026-12-02, end of day)

Task: `L-goldbach-b13-residual-point-concentration` (459 points, lease held by
`wufanghan703-commits`, branch
`goldbach/L-goldbach-b13-residual-point-concentration/bd2b6560`).

This note records the *chain of verified Lean facts* we have built and the one
estimate that remains. Everything below was compiled with the desk's pinned
toolchain (`lake build`, exit 0) and, where it touches desk modules, against the
desk's own `lake-manifest.json` (Lean 4.36.0 / Mathlib `fc4f59e5`).

## 1. The frozen statement

`B13ResidualPointConcentration.lean` states, with 88 local `let`s,

```
statementTarget : ∀ e > 0, ∃ N, ∀ n ≥ N, Even n → energy n ≤ mean n n.sqrt + e
```

where `energy n = (‖residual n‖ / n)^2`, `mean n H = (Σ_{j≤H} energy (n+2j))/(H+1)`
and `residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n)`.

## 2. Verified reduction to the desk's energy notions

`Conjectures/Goldbach/B13StatementBridge.lean` (ours):

* `statementTarget_iff_pointConc : statementTarget ↔ GoldbachB13Reduction.PointConc B13WindowDelivery.frozenResidual`
* `statementTarget_iff_saving_source : statementTarget ↔ B13MeanTransfer.saving B13EarlyTransfer.source`

`B13WindowDelivery.frozen_far / frozen_inside_high / frozen_outside_low /
frozen_outside_high` (desk module) identify the four parts with
`frozenParts := (farCount, insideHigh, outsideLow, outsideHigh)` by `rfl`, and
`B13WindowDelivery.reduced_residual_eq : b13ReducedResidual = frozenResidual`.

## 3. Verified analytic interface (Mtrya's displacement criterion)

`B13DisplacementEnergy.lean` (ours, Mathlib-only):

```
saving_of_energy_mean_of_displacement :
  EnergyMeanSmall f → DisplacementSmall f → Saving f
```

with

```
Saving f            := ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → ‖f n‖ ≤ δ * n
EnergyMeanSmall f   := ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → meanf f n n.sqrt ≤ δ
DisplacementSmall f := ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → ∀ j ≤ n.sqrt, ‖f n − f (n+2j)‖ ≤ δ * n
```

`B13TaskDisplacement.lean` (ours) instantiates it:

* `energyMeanSmall_frozenResidual` — the energy-mean hypothesis is **proved**
  from the desk's two accepted mean theorems (`B13MeanTransfer.short_window`,
  `B13MeanTransfer.dyadic`);
* `statementTarget_of_displacement_only : DisplacementSmall frozenResidual → statementTarget`.

So the entire task is now equivalent to the single estimate

```
∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → ∀ j ≤ √n,
  ‖frozenResidual n − frozenResidual (n + 2j)‖ ≤ δ · n .        (★)
```

## 4. Verified counting toolkit for (★)

* `B13CrtCount.card_filter_dvd_le` — solutions of `g∣t ∧ h∣(n−t)` in `[1,n)` are
  injective into `range ((n−1)/lcm(g,h) + 1)`.
* `B13CrtTwoSided.card_filter_modEq_eq` — exact class count
  `card = (b − 1 − t₀)/L + 1` when `a ≤ t₀ < a+L` and `t₀ < b`.
* `B13CrtCount2.card_le_of_pairwise_modEq` — any set in `[a,b)` with one common
  class mod `L` has size `≤ (b−a)/L + 1`.
* `B13CrtCount3.card_filter_modEq_le` — the same without a distinguished class.
* `B13CrtWindow.card_window_add_le` — growing the window by `2j` adds at most
  `(2j)/L + 1` elements per class.
* `B13CrtClass.div_le_div_add_one`, `card_class_shift_le` — shifting the class by
  at most `L−1` changes the count by at most 1.
* `B13CrtClass.card_displacement_le` — matched-row two-sided displacement:
  `C(n+2j) ≤ C(n) + (2j)/L + 2` and conversely.

Measured drift (`tools/b13_rowdiff_probe.py`, exact interval bookkeeping):
`|X n Δ X(n+2j)| ≈ 6.2 j` (n = 10⁷, j = 3162 → 19,671 rows), i.e. a change of
`j` in the target shifts only `O(j)` of the `~3·10⁷` rows; `|longLow n Δ longLow(n+2j)| ≤ 2`.

## 5. What remains

(★) is the pointwise core of the B13 paper (the desk's own discussion #7344
identifies it with the narrow-band DFI/Kloosterman bilinear form; every published
bound is short by `n^{0.03+ε}`). None of the ten accepted `B13*` modules proves
`saving` for `source` or for any of the four parts — they give exactly the 30-step
`distance` chain plus the two mean theorems, which is what we used in §2–§3.

Consequently:

* no submission is possible until (★) is proved;
* the lease is kept, the reduction above is repeatable and kernel-verified;
* if (★) is ever proved elsewhere, `statementTarget_of_displacement_only`
  finishes the task in one line.

## 6. Row-set drift (new, verified)

B13XDrift.lean (Mathlib-only, lake build Conjectures.Goldbach.B13XDrift, exit 0,
18,251 jobs) formalises the drift measured numerically in §4:

* InX_drift_left — every row of X n either stays in X (n+2j) or falls below a
  new lower bound:  ≤ U (n+2j) or *b ≤ Lcap (n+2j);
* InX_drift_right — every row of X (n+2j) either was in X n or sits above an
  old upper bound:  > B1 n or *b > n;
* mem_Xf_iff — the predicate spelling agrees with the Finset definition.

Proof note: obtain on a dependent conjunction reverts the numeric parameter
(
 turns into an inaccessible pattern variable and later goals report
"unknown identifier n"); the file uses projections (h.2.2.1.1, …) instead.
### 6.1 Size of X n

B13XCard.card_Xf_le (Mathlib-only, lake build Conjectures.Goldbach.B13XCard,
exit 0, 18,253 jobs): for U n ≤ B1 n,

`
(Xf U B1 Lcap n).card ≤ (B1 n − U n) · (n / (U n + 1))
`

because  > U n forces  ≤ n/(U n+1). Combined with B13XDrift this reduces
|X n Δ X (n+2j)| to O((B1 − U) + j·log n) arithmetic (matching the measured
≈ 6.2 j).