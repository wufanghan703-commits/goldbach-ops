# Desk bug report: the 4.6755 target is below the known optimum

**Task.** `L-square-packing-seventeen-upper-46755` — "pack 17 independently
rotatable unit squares into a square of side `9351/2000` (boundary contact
allowed, interiors disjoint)", worth 1239 points at the time of writing.

**Status of the proposition: false.** The best known packing of 17 unit squares
has side

    s(17) = 4.6755300936045509516342148538535...

and this is now a *proved* optimality statement, not a numerical record: the
public development <https://github.com/ofitzharding/sq17-lean> (release v1.0.0,
2026-10-13) proves

```lean
theorem Sq17.square17_optimality (L : ℝ) :
    Sq17.HalfPlaneAssembly.PlainPacking L ↔ Sq17.EndpointGeometry.side ≤ L
```

where `side = (6 + 4t)/(1 + 2t - t²)` is evaluated at a certified algebraic root
`t` of the endpoint polynomial.  Two independent adversarial reviews retained by
the packaging-data project (`jlevy/squares`, `docs/project/reviews/`) accepted
the proof, its clean-build receipt records `CLEAN_SOURCE_BUILD_ACCEPTED`, 4951
rebuilt modules, no unexpected axioms, and the trust base is
`propext`, `Classical.choice`, `Quot.sound` plus `native_decide` facts.

**The contradiction is exact and quantitative.** `t` lies in the box
`[M - 10⁻¹², M + 10⁻¹²]` with

    M = 0.362043893314323383453621978739944164218293243036741520638379,

so `side` lies in `[4.6755300936033173, 4.6755300936057847]`, while the desk
constant is `9351/2000 = 4.6755`.  The constant misses the bottom of that
interval by `3.00936e-05`.  (Checking `M`'s 60 digits and the two rational
brackets is `norm_num` work; the interval arithmetic is in `verify_interval.py`
and, kernel-checked, in `SquarePackingEndpoint.lean`.)

**Why "boundary contact allowed" does not rescue it.**  `side > 9351/2000`
means every configuration has a pair whose interiors overlap, regardless of
allowances for touching.

## Suggested fix

1. Replace the constant with one strictly above the optimum, e.g.
   `46756/10000 = 4.6756`, or the sharper `467553009360456/10¹⁴` — both are
   proved feasible in this repository from the desk's own `inside`/`fits`
   definitions, with exact rational centres and rotations
   (`SquarePacking46756.lean`, `SquarePackingUltra.lean`).
2. If a task at `9351/2000` is wanted, restate it as a *refutation* target
   (`¬ fits 17 (9351/2000)`); it is true but needs the imported optimality
   theorem, which the desk's import allow-list currently excludes.
3. The sibling task `...-lower-4661` is unaffected: `4.661` is above the
   verified lower bound `4.66044` and below `s(17)`, so it is genuinely open.

## Evidence in this repository

| claim | file |
|---|---|
| `4.6755 < side(t)` on the 10⁻¹² root box | `SquarePackingEndpoint.lean` |
| `fits 17 (46756/10000)` | `SquarePacking46756.lean` |
| `fits 17 (467553009360456/10¹⁴)` (9.05e-15 above optimum) | `SquarePackingUltra.lean` |
| `Fits L ↔ PlainPacking L` (definition matching) | `SquarePackingRefutation.lean` |
| `¬ Fits (9351/2000)` modulo the imported theorem | `SquarePackingRefutation.lean` |
| independent recomputation of every certificate | `audit.py` |
