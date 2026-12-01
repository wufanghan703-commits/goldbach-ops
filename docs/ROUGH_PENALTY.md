# RoughPenalty: the r = 14 analytic input as one explicit inequality (verified)

`artifacts/RoughPenalty.lean` builds against the pinned toolchain
(`lake build Conjectures.Goldbach.RoughPenalty`, exit 0, 154 s; dependency
`RoughWeight` rebuilt in 811 s, 18259 jobs total).

    weighted_pos_of_penalty_lt_card :
      0 < |primeSet n| -> 0 < lam ->
      sum_{p in primeSet n} penalty (n-p) y < |primeSet n| * lam ->
      0 < sum_{p in primeSet n} (1 - penalty (n-p) y / lam)

    exists_length_le_of_penalty_bound :
      ... same hypotheses plus size and budget bounds ...
      -> exists p in primeSet n, (n - p).primeFactorsList.length <= r

So the frozen task is now reduced, in Lean, to the single analytic inequality

    sum_{p <= n, p prime, 2 <= n-p} penalty (n - p) (exp 20)  <  7.58 * |primeSet n|

for every even n in the two ranges (with `r = 14`, `b <= 7.42`), plus the
corresponding statement for `r = 4`, which `docs/SIEVE_GAP.md` shows is out of
reach of this method (budget 5.0615 > 5).