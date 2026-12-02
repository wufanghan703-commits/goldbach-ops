# b13 point-concentration task: exact bottleneck

Date: 2026-12-02. Task: `L-goldbach-b13-residual-point-concentration`
(143 → 357 pts, frozen statement 10,611 chars / 78 `let`s).

## What the desk has already accepted on main

Ten B13 modules (about 5.2 MB of proofs, all accepted):

| module | proved shape |
|---|---|
| `B13ResidualShortWindowConcentration` | `mean g n √n ≤ mean g n n + e` (g = `B13WindowDelivery.frozenResidual`) |
| `B13ResidualDyadicMeanSquare` | `mean g n n ≤ e` |
| `B13InnerLowNearAndEndpointSaving` | `saving ((weilNearLowInterior − reverseWeilCutOnOriginal) − innerLowFarCountDiscrepancy)` |
| `B13InnerLowFarShortLeftSaving` | `saving farCount` |
| `B13InnerLowFarDiagonalAndEdgesSaving` | pointwise saving of the far diagonal/target-edge terms |
| `B13BoundedStepProductSaving` | `saving (insideLow + insideHigh)` |
| `B13BilateralVaughanReduction` | pointwise saving of the bilateral-Vaughan corrections |
| `B13NondividingResidueReduction` | `saving ((insideLow + insideHigh) − (retainedLow + retainedHigh))` |
| `B13FarInnerArithmeticCuts` | `saving ((insideLow + insideHigh) − (retainedLow + retainedHigh))` (far-inner variant) |
| `MixedB13ShortEvenMean` | `B13MeanTransfer.inputBound B13EarlyTransfer.source`, i.e. `mean source n H ≤ C n^(−13/512)` |

The accepted big file builds the chain

```
B13EarlyTransfer.source  --distance-->  rightVaughanRemainder  --…-->
afterBothWeilAndExteriorHalfExact  --distance-->  b13ReducedResidual (= frozenResidual)
```

where every step is a `B13MeanTransfer.distance` whose correction term has
a pointwise `saving` lemma. The equivalence theory is in
`B13MeanTransfer` (`saving`, `energy`, `mean`, `distance`, `inputBound`,
`mean_eventually_small`, `dyadic`, `short_window`).

## What the open task really is

`energy g n = (‖g n‖ / n)²` and `mean g n H` is the average of
`energy g (n + 2j)` over `j ≤ H`. The task alone does not force
`energy g n → 0` (a large window mean makes the inequality easy), but the
two accepted sibling statements say exactly that the window mean is small:
combining `mean g n √n ≤ mean g n n + e` with `mean g n n ≤ e` gives
`mean g n √n ≤ 2e`. Hence `energy g n ≤ 3e` eventually, i.e. `saving g`;
the converse (`saving g → PointConc g`) is immediate because the mean is
nonnegative. This is formalised in `lean/B13PointReductionAbstract.lean`
(`saving_of_pointConc`, `pointConc_of_saving`, `pointConc_iff_saving`,
compiled with Lean 4.36.0, exit 0). So with the accepted means one gets

```
PointConc g  ↔  saving g          (g = frozenResidual)
```

and the accepted `distance source g` gives

```
PointConc g  ↔  saving B13EarlyTransfer.source.
```

So the open task is **exactly the pointwise saving of the mixed-integral
source**:

and this is formalised against the desk's own definitions in
`artifacts/b13/B13PointTaskReal.lean` (module
`Conjectures.Goldbach.B13PointTaskReal`, built with `lake build`, exit 0):

```
theorem B13PointTask.task_iff_saving_source :
  PointConc B13WindowDelivery.frozenResidual ↔
    B13MeanTransfer.saving B13EarlyTransfer.source
```

Together with the accepted `frozen_distance` and the dichotomy for the two
sibling tasks, `PointConc frozenResidual` is the last unconsumed conjunct of
the whole `frozenGoal`.

This is also why the desk split the original b13 goal three ways: the two
mean objectives are the L² half (done), the point one is the pointwise
half (open), and by the equivalence in the 3.1 MB evidence file
(`Saving ↔ LongMean ∧ WindowConcentration ∧ PointConcentration`) the point
objective alone is equivalent to the whole `frozenGoal`.

## Where the difficulty is

`saving source` is a pointwise (not L²) circle-method estimate for
`mixedIntegral n (bandCoefficient n (cutoffB n) (upperCut n) vonMangoldt)`,
i.e. a bound `‖source n‖ ≤ ε n`. The accepted material contains:

* L²/mean control of `source` (`inputBound`: `mean source n H ≤ C n^(−13/512)`),
* pointwise savings for every *correction* along the transfer chain,

but **no pointwise saving for any of the four parts of the frozen
residual** (`innerLowFarLongLeftBulk`, `symmetricHighInterior`,
`lowExteriorWithLeftHalfRemoved`, `highExteriorCentered`) and none for
`source` or `afterBothWeilAndExteriorHalfExact`. That is the remaining
analytic work: a first-derivative/stationary-phase (Weil-type) pointwise
bound for the mixed integral, replacing the second-moment argument used
for the mean tasks.

## Consequence for the submission

A submission cannot assemble the frozen target from accepted modules
alone. The shortest honest submission path would be a proof of
`saving source` (or of the four part savings), after which the desk's own
`change`-style reduction finishes the file in about ten lines, importing
`Conjectures.Goldbach.B13ResidualDyadicMeanSquare` and
`Conjectures.Goldbach.B13ResidualShortWindowConcentration`.

Local reproduction: the ten accepted modules were downloaded into
`gb-mertens/lean/Conjectures/Goldbach/` and rebuilt with the desk toolchain
(Lean 4.36.0, Mathlib `fc4f59e5`); `lake build
Conjectures.Goldbach.B13PointTaskReal` is green (18,267 jobs). The two
verified files are in `artifacts/b13/`:
`B13PointReductionAbstract.lean` (pure Mathlib: `saving ↔ pointConc` modulo
the window mean bound, compiled with `lake env lean`, exit 0) and
`B13PointTaskReal.lean` (instantiation on `frozenResidual` /
`B13EarlyTransfer.source`). The abstract `energy`/`mean` are definitionally
the desk's `B13MeanTransfer.energy` / `B13MeanTransfer.mean`
(`rfl` in `B13PointTaskReal.lean`).

## Status (2026-12-02 15:35 +08)

The desk claim on L-goldbach-b13-residual-point-concentration was released with
reason missing_lemma after the equivalence above was machine-checked; the
findings were posted to discussion #7344
(https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7344#discussioncomment-20073838).
The remaining gate is the pointwise saving of B13EarlyTransfer.source (DFI-type
Kloosterman fractional sums), not bookkeeping.


Axiom check (2026-12-02 16:05): `#print axioms B13PointTask.task_iff_saving_source` -> `[propext, Classical.choice, Quot.sound]`.

## 2026-12-02 17:30 — statement bridge (verified)

`B13StatementBridge.lean` (in `gb-mertens/lean/Conjectures/Goldbach/`, copy in
`artifacts/b13/`) reproduces the desk's frozen 10,611-char statement verbatim as
`B13Bridge.statementTarget` and proves, by definitional unfolding of the shared
85-`let` vocabulary plus `frozenParts`:

* `statementTarget_iff_pointConc : statementTarget ↔ GoldbachB13Reduction.PointConc B13WindowDelivery.frozenResidual`
* `statementTarget_iff_saving_source : statementTarget ↔ B13MeanTransfer.saving B13EarlyTransfer.source`

Both compile green with `lake env lean` (Lean 4.36.0, Mathlib fc4f59e5).
Consequence: the desk task is *definitionally* the open B13 point-concentration
statement and is equivalent to the pointwise mixed-integral bound
`saving B13EarlyTransfer.source`; no accepted module on main supplies that bound.
