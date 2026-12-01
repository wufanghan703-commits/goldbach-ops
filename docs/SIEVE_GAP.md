# Why `L-goldbach-finite-rough-four-fourteen` is out of reach with the published weight

The frozen statement needs, for every even `n`,

* `n < exp (exp 5)`  => a prime `p` with `2 <= n - p` and `Omega (n - p) <= 14`,
* `n < exp (exp (19/5))` => the same with `Omega (n - p) <= 4`.

## Richert weight budget

Published in `Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven` (namespace
`GoldbachRichert`):

* `penalty a y = sum_{q^e || a} e * max (1 - log q / log y) 0`
* `factor_budget : (Omega a : R) - log a / log y <= penalty a y`
* `weighted_count_le : (forall a in A, log a / log y <= b) -> b + lam <= r + 1 ->
  sum_{a in A} (1 - penalty a y / lam) <= #{a in A : Omega a <= r}`

So a *positive* weighted sum over `a = n - p` yields some `p` with
`Omega (n - p) <= r`. The classical choice takes `lam` at least the total
penalty mass, `sum_{2 < q < y} 1/(q - 1) ~ log log y + M` (`M = 0.2615`), and
`b = log n / log y`. Hence feasibility needs

    f(u) = log n / u + log u + M <= r + 1      (u = log y).

Numerically (`richter_budget.py`):

| r  | log n (max) | min f(u) | budget r+1 | verdict |
|----|-------------|----------|------------|---------|
| 4  | 44.7        | **5.0615** | 5        | infeasible (deficit 0.0615) |
| 14 | 148.413     | 6.2615   | 15         | feasible in budget |

The optimum for `r = 4` sits at `u = log n`, i.e. `y ~ n`, where the sieve level
is vacuous (sifting up to `n` leaves only `n - p = 1` or a prime — that is
Goldbach itself). Restricting to the meaningful linear-sieve range `b >= 2`
gives `log y <= 22.35`, hence `lam >= log log y + M = 3.107 > 3 = 5 - b`: still
infeasible.

## Consequence

* the `r = 14` branch is *within budget* for a linear-sieve + Richert
  formalisation (still a multi-week analytic formalisation: Buchstab/Omega_1
  upper bound and Omega_2 lower bound with explicit constants);
* the `r = 4` branch cannot be reached by the Richert weight at all — it needs
  a Chen-strength parity-breaking argument. For scale, the desk's own
  `CentralPrimeAlmostPrimeSeven` (a *weaker* `Omega <= 7` statement on a
  different sequence) is a 1,005,916-byte development.

`RoughSieve.lean` therefore reduces the task exactly to this missing analytic
input; nothing else in the statement is open.