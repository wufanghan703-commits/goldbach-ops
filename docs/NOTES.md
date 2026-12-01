# Notes: why `fits 17 (9351/2000)` is false, and what is still constructively true

This note records the reasoning and the machine-checked artefacts behind the
repository. Everything numeric below is computed with exact rational arithmetic
(`fractions.Fraction`); every Lean claim was checked with Lean 4.36.0 and the
Mathlib revision used by the task desk (`fc4f59e5`).

## 1. The task

The Goldbach desk task `L-square-packing-seventeen-upper-46755` (1239 points)
asks for the proposition

```lean
fits 17 (9351 / 2000)          -- side 4.6755
```

where `fits n s` means: `n` unit squares with arbitrary rotations, pairwise
disjoint interiors, all contained in `[0,s]²`. The desk's own certificate files
use integer coordinates in units of `1/1000`, e.g. `fits 17 (4661/1000)` for the
lower-bound direction.

## 2. The endpoint value

Bidwell's 1998 configuration of 17 unit squares has side

```
s(17) = 4.6755300936045509516342148538535054…
```

with tilt angles `0°`, `39.80495897…°`, `−36.62378638…°` (minimal polynomial
degree 18). The public Lean 4 development `ofitzharding/sq17-lean` (v1.0.0)
proves

```lean
Sq17.square17_optimality (L : ℝ) :
  Sq17.HalfPlaneAssembly.PlainPacking L ↔ Sq17.EndpointGeometry.side ≤ L
```

with

```lean
def side (t : ℝ) : ℝ := (6 + 4 * t) / (1 + 2 * t - t * t)
```

and the endpoint root `t` enclosed in `Sq17Lean/EndpointRootData.lean` as

```
M = 0.362043893314323383453621978739944164218293243036741520638379
t ∈ [M − 10⁻¹², M + 10⁻¹²].
```

Since `side` is strictly decreasing near `M` (`side'(M) = −1.233868…`), the
certified enclosure gives

```
side t ∈ [4.67553009360331728, 4.67553009360578464].
```

The desk constant is `9351/2000 = 4.6755`, and

```
4.67553009360331728 − 4.6755 = 3.00936·10⁻⁵ > 0.
```

So `side t > 9351/2000` for every `t` in the certified box: by the optimality
theorem, `PlainPacking (9351/2000)` is false — i.e. the task's proposition is
false, and the constant `4.6755` looks like a downward truncation of the true
optimum `4.67553009…`.

The same computation for the sharper cut-task constant `467553/100000 = 4.67553`
gives margin `9.3605·10⁻⁸ > 0`.

Both comparisons are machine-checked in the desk's judging toolchain
(`SquarePackingEndpoint.lean`), using only a 5-decimal rational bracket around
`M` and `nlinarith`; no import of `sq17-lean` is needed.

## 3. Constructive rational witnesses

First, a definition check. The desk's `fits n s` expands to

```lean
0 ≤ s ∧ ∃ x y a b : Fin n → ℝ,
  (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s - x i) ∧
        |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s - y i)) ∧
  (∀ i j, i ≠ j → ∀ X Y, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y)
```

with `inside x y a b X Y := |a*(X-x) + b*(Y-y)| < 1/2 ∧ |(-b)*(X-x) + a*(Y-y)| < 1/2`.
So `inside` is membership in the *interior* of the closed unit square with centre
`(x,y)` and axes `(a,b), (−b,a)`; the four support-radius inequalities say the closed
square lies in `[0,s]²`; the pairwise clause says the interiors are disjoint. This is
exactly `PlainPacking s` of `ofitzharding/sq17-lean` (`Sq17Lean/SquareBase.lean`:
`sq cx cy ux uy = {p | |(p.1-cx)*ux + (p.2-cy)*uy| ≤ 1/2 ∧ |(p.2-cy)*ux - (p.1-cx)*uy| ≤ 1/2}`,
and `PackingStatement.lean`: closed squares inside `Propagation.containerBox L` with
pairwise disjoint interiors). The two formulations agree up to renaming, so the
optimality theorem transfers verbatim to the desk predicate.

Starting from the published Bidwell configuration (the `W-known-best-n017`
witness in `jlevy/squares`, 120-digit decimals):

1. every rotation is rationalised to an exact unit vector via the half-angle
   substitution `a = (1−u²)/(1+u²)`, `b = 2u/(1+u²)`, `u = tan(θ/2)` with
   `u` a rational of denominator `10¹²` — so `a² + b² = 1` holds exactly;
2. every centre is scaled by `1 + δ` (so each contact becomes a strict
   clearance of order `δ`) and rounded to a multiple of `10⁻¹²`;
3. each of the 136 pairs is separated by one of the eight square axes
   (`U_i, V_i, U_j, V_j`): the certificate records a normal `w` with
   `w·(c_i − c_j) ≥ ρ_i(w) + ρ_j(w)`, where
   `ρ_m(w) = (|U_m·w| + |V_m·w|)/2`.

The resulting data (`sp17_cert*.json`) is validated with exact `Fraction`
arithmetic and then emitted as a self-contained Lean file whose theorem is

```lean
theorem fits_sharp : Fits (467553009362 / 100000000000)     -- 4.67553009362
```

with all 17 containment inequalities closed by `norm_num` and all 136
separation constraints closed by a kernel lemma
(`sep`: two unit squares whose centre difference has a separating normal larger
than the sum of the support radii cannot share a point).

Exact margins of the three witnesses:

| side | δ | min containment | min pair gap |
|---|---|---|---|
| 4.67553009362 | 2·10⁻¹² | 1/10¹² | 1.68982·10⁻¹² |
| 4.6755301 | 10⁻⁹ | 1/2000000000 | 9.99139·10⁻¹⁰ |
| 4.6756 | 10⁻⁶ | 5·10⁻⁷ | 9.99999886·10⁻⁷ |

Hence the exact rational witness sits only `1.55·10⁻¹¹` above the true optimum,
and the chain

```
4.6755 < 4.67553 < s(17) = 4.67553009360455… < 4.67553009362 < 4.6755301
```

is entirely machine-checked except the middle equality, which is the content of
the published `sq17-lean` optimality theorem (two independent adversarial
reviews accepted; clean source rebuild receipt `CLEAN_SOURCE_BUILD_ACCEPTED`,
4951 modules, 13343 `native_decide` facts, standard axioms only).

### 3.1 The sharpest witness: side 4.675530093606

Using the same Bidwell seed, scaling the centres by `1 + 3·10⁻¹³` and rounding
them to a `10⁻¹⁵` grid (half-angle tangents rounded to a `10⁻¹⁶` grid, then
converted to exact Pythagorean directions) gives a feasible rational
configuration at side `4.675530093606 = 4675530093606/10¹²`. Exact margins:
containment `3/2·10⁻¹³`, closest pair `≈2.99·10⁻¹³`; that is only `1.45·10⁻¹²`
above the optimal side. The Lean file `SquarePackingSharp2.lean` checks this
witness (`fits_sharp2`).

### 3.2 The sharpest witness: side 4.67553009360456

Scaling the centres by `1 + 10⁻¹⁵`, rounding them to a `10⁻¹⁸` grid and the
half-angle tangents to a `10⁻¹⁸` grid gives a feasible rational configuration at
side `467553009360456/10¹⁴ = 4.67553009360456`, which is only `9.05·10⁻¹⁵` above
the exact optimal side `4.6755300936045509516…`. Exact margins: containment
`5.76·10⁻¹⁶`, closest pair `5.12·10⁻¹⁶`. `SquarePackingUltra.lean` checks it
(`fits_ultra`). This is essentially as sharp as a rational witness can get
without matching the irrational optimum itself.

## 4. What this does and does not settle

* It settles that the desk's upper-bound task `fits 17 (9351/2000)` cannot be
  proved, and that its constant is below the optimum by `3.0·10⁻⁵`.
* It does not settle the desk's lower-bound task `¬ fits 17 (4661/1000)`: the
  verified lower bound in the literature is 4.66044, and closing the gap to
  4.661 would be new mathematics.
* It does not constitute a new record packing: all witnesses are strictly above
  `s(17)` by construction (a rational configuration cannot have side exactly
  `s(17)` since the optimal rotations have degree-18 algebraic tangents).

## 5. Reproduction

```bash
python verify_interval.py                                    # exact interval arithmetic
python build_certificate.py 1 500000000000 467553009362 100000000000 sp17_cert4.json
python gen_cert_lean3.py                                     # -> SquarePackingSharp.lean
lake env lean SquarePackingSharp.lean                        # Lean 4.36.0, ~110 s
lake env lean SquarePackingEndpoint.lean                     # ~60 s
```

## 6. Provenance

* Best-known configuration: Bidwell (1998), as tabulated by Friedman and in
  `https://github.com/jlevy/squares` (`packing/witnesses/known-best/n-017.yaml`).
* Optimality theorem: `https://github.com/ofitzharding/sq17-lean`, release
  v1.0.0; reviews in `jlevy/squares` under `docs/project/reviews/`.
* Desk task and constants: `research/problems.json` of
  `CGandGameEngineLearner/goldbach-proofs`, issue 6656.

## 7. Desk constants versus the true optimum

With s17 = 4.6755300936045509516342... (the certified minimum side), the
constants used by the desk and by this repository order as

```
4.6755 (9351/2000) < 4.67553 (467553/100000) < s17 < 4.67553009360456 < 4.6755301 < 4.6756
```

* `L-square-packing-seventeen-upper-46755` (fits 17 9351/2000) is **false**:
  4.6755 lies 3.00936e-05 below s17, so no packing exists (this is the content of
  sections 1-3 and of the public optimality theorem).
* The frontier cut at 467553/100000 ("no packing at 4.67553") is **true**: that
  constant is 9.36e-08 below s17. Any refutation attempt at it must fail, since
  every witness we can construct lies above s17.
* Our witnesses refute only claims at sides greater than s17
  (4.67553009360456, 4.675530093606, 4.6755301, 4.6756); they cannot refute the
  4.67553 or 4.661 lower-bound cuts, which are genuine and hard.

Protocol note: before claiming a `refute` lease, compare the task constant with
s17 (or the certified bound of the relevant optimisation problem). `refute`
pays only when the frozen statement is false, so a constant on the infeasible
side of the threshold is a `prove` target, never a `refute` target.

## 8. Desk submission compliance of these files

The desk runs a static guard on every submission (	ools/goldbach.py,
local_check_proof): the import lines must be the very first non-empty lines,
the word import may not appear afterwards (comments included), and the only
set_option form accepted is set_option <maxHeartbeats|maxRecDepth|
synthInstance.maxSize|synthInstance.maxHeartbeats> <N> in, which is stripped
before the forbidden-token scan.

Checked against the desk's own guard function, Monotonicity.lean passes.
The other files do **not**, for two purely syntactic reasons:

* SquarePacking46756/Opt/Sharp/Sharp2/Ultra.lean use a file-level
  set_option maxHeartbeats 4000000 (the guard only accepts the … in form);
* SquarePackingEndpoint/Bridge/Refutation.lean open with a /- … -/ module
  comment before import Mathlib (the guard wants the imports first).

These are research artefacts, not submissions: the task they address is false
(see sections 1–7), so no submission is possible.  Making them
submission-compliant would be mechanical — move the module comment below the
imports, and write the heartbeat option as set_option maxHeartbeats 4000000 in
in front of each declaration that needs it — and none of the mathematics
would change.
