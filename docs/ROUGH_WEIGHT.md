# RoughWeight: Richert weighted-sieve bridge (verified)

`artifacts/RoughWeight.lean` compiles against the pinned toolchain (Lean 4.36.0 + Mathlib
fc4f59e5) with `lake env lean` (exit 0, 459 s), importing the verified community module
`Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven`.

It specialises Richert's `weighted_count_le` to the shifted set
`primeSet n = {p <= n : p prime, 2 <= n - p}` and proves

    exists_cardFactors_le_of_weighted_pos :
      (forall p in primeSet n, log (n-p) / log y <= b) ->
      b + lam <= r + 1 ->
      0 < sum_{p in primeSet n} (1 - penalty (n-p) y / lam) ->
      exists p in primeSet n, Omega (n - p) <= r

plus the `primeFactorsList.length` form used by the frozen statement
(`exists_length_le_of_weighted_pos`).

So the frozen task reduces to a single analytic statement: positivity of that
weighted sum for every even n in the two ranges. See `docs/ANALYTIC_INPUTS.md`
for the four inputs the r = 14 branch still needs, and `docs/SIEVE_GAP.md` for
why the r = 4 branch is structurally out of reach of this method.