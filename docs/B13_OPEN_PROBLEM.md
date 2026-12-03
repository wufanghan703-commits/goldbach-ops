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

