# Frozen task statements (verbatim)

These are the exact propositions the Open Conjecture Platform (goldbach.tech) prices at 1239 points each.  They are copied verbatim from the desk registry file
`research/problems.json` of https://github.com/CGandGameEngineLearner/goldbach-proofs
(commit `a42401204bb8e21b33f806cdbe0e0735f8b3aba8`, re-checked at `751cb05d`),
field `statement`, without any reformatting.  A SHA-256 of each statement string is
given so the copy can be checked against the registry.


## `L-square-packing-seventeen-upper-46755`

| field | value |
|---|---|
| points | None |
| role | target |
| track | seventeen-square-frontier |
| challenge_only | True |
| module | `Conjectures.SquarePacking.SeventeenUpper46755` |
| file | `lean/Conjectures/SquarePacking/SeventeenUpper46755.lean` |
| imports | `Conjectures.SquarePacking.RotatedSquareContainment`, `Conjectures.SquarePacking.RationalRotation`, `Conjectures.SquarePacking.AxisDotCertificate`, `Conjectures.SquarePacking.ScaledBoxTwoAxes` |
| source | https://squaremath.org/cases/17.html |
| statement sha256 | `13b56f8c72d8ceafd5583a4ae3cf0d567b6061c203423e77359ce63ac901c798` |

Plain statement (zh): 在边长 4.6755 的正方形中放入 17 个可独立旋转的单位正方形，允许边界接触，内部互不重叠。

Plain statement (en): Pack 17 independently rotatable unit squares in a square of side 4.6755, allowing boundary contact and forbidding overlap of interiors.

```lean
let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2; let fits := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ ∃ x y a b : Fin n → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y); fits 17 (9351/2000)
```

Refuted by `Sq17Bridge.desk_upper_task_statement_false` in
`SquarePackingRefutation.lean`: after expanding the `let` prelude the
statement is `fits 17 (9351/2000)`, and the optimum is
`s(17) = 4.6755300936045509516342… > 4.6755`.  See `DESK_BUG.md`.


## `L-square-packing-seventeen-lower-4661`

| field | value |
|---|---|
| points | None |
| role | target |
| track | seventeen-square-frontier |
| challenge_only | True |
| module | `Conjectures.SquarePacking.SeventeenLower4661` |
| file | `lean/Conjectures/SquarePacking/SeventeenLower4661.lean` |
| imports | `Conjectures.SquarePacking.SeventeenWeightedBridge4661` |
| source | https://squaremath.org/cases/17.html |
| statement sha256 | `f539e9024af0d8305063706dc9c7aeb2bc4c5927e5d6b707e982fef050eb8816` |

Plain statement (zh): 证明边长 4.661 的正方形无法容纳 17 个可自由旋转的单位正方形。

Plain statement (en): Rule out an unrestricted seventeen-square packing at side 4.661.

```lean
let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2; let fits := fun (n : ℕ) (s : ℝ) => 0 ≤ s ∧ ∃ x y a b : Fin n → ℝ, (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2*x i ∧ |a i| + |b i| ≤ 2*(s-x i) ∧ |a i| + |b i| ≤ 2*y i ∧ |a i| + |b i| ≤ 2*(s-y i)) ∧ (∀ i j, i ≠ j → ∀ X Y : ℝ, inside (x i) (y i) (a i) (b i) X Y → ¬ inside (x j) (y j) (a j) (b j) X Y); ¬ fits 17 (4661/1000)
```

This one is **not** refuted here.  `¬ fits 17 (4661/1000)` is true
because `4.661 < s(17)`; it is a genuine open lower-bound problem
(the certified lower bound in the literature is 4.66044).  Our witness at
side `4.67553009360456` does not help with it.


## Why the upper statement is false

The predicate `fits` above is the desk's own definition.  `fits 17 s` says:
17 unit squares, each independently rotated, have interiors inside `[0,s]^2`
(boundary contact allowed).  The public Lean 4 development
https://github.com/ofitzharding/sq17-lean proves
`PlainPacking L ↔ side ≤ L` where `side` is an explicit algebraic number;
`SquarePackingRefutation.lean` proves the desk predicate equivalent to
`PlainPacking` (`Sq17Bridge.fits_iff_plainPacking`), so `fits 17 s` is false
for every `s < side`.  Since `9351/2000 = 4.6755 < side`, the statement is false.

## Definition check against the registry text

SquarePackingRefutation.lean defines inside and Fits directly instead of
repeating the registry's let chain.  compare_definitions.py extracts both
registry bodies from 
esearch/problems.json, strips the lambda prefixes,
specialises Fin n to Fin 17, removes whitespace, and compares:

    python compare_definitions.py --problems ..\goldbach-proofsesearch\problems.json                                   --ref SquarePackingRefutation.lean
    inside MATCH (46 characters, whitespace ignored)
    Fits   MATCH (169 characters, whitespace ignored)

So the proposition refuted here is the registry proposition character for
character, not a paraphrase of it (exit code 0 on a match, 1 on a difference).
