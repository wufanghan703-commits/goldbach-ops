# Analytic inputs still needed for `L-goldbach-finite-rough-four-fourteen`

Status 2026-12-01 23:45. `RoughSieve.lean` compiles (see `docs/ROUGH_SIEVE.md`);
`RoughWeight.lean` turns a positive weighted sum into `exists p, Omega (n - p) <= r`
via the verified `GoldbachRichert.weighted_count_le`. So the task is exactly:

    for every even n in the two ranges,  sum over primes p <= n of
    (1 - penalty (n - p) y / lam) > 0.

## r = 14 branch: feasible budget, four concrete pieces

Take `y = exp 20` (`b = log n / log y <= 148.41/20 = 7.42`), `lam = 7.58`
(budget `b + lam = 15 = r + 1`), and the classical bound
`sum_{2<q<y} (1 - log q / log y)/(q - 1) ~ log log y + 0.2615 - 1 = 2.30 < lam`,
so the weighted sum is at least `(1 - 2.30/7.58) * pi n > 0`.

The four Lean-side inputs:

1. **pi lower bound** for `n >= N0`: `pi n >= c * n / log n` with explicit `c`.
   Available ingredients: `Chebyshev.psi_ge'`, `theta`/`pi` comparisons
   (`Chebyshev.psi_le_primeCounting_mul_log`).
2. **Averaged AP count upper bound**:
   `sum_{2 < q < y} (1 - log q / log y) * #{p <= n : q | n - p}
      <= (log log y + 0.2615 - 1 + o(1)) * pi n`.
   This is the standard Brun-Titchmarsh / large-sieve average; the desk has
   `AnalyticLargeSieve.large_sieve (M N Q) (c : N -> C)` and
   `SelbergSharpLargeSieve` (Möbius + Farey kernels) as raw material, but no
   ready-made `sum over q of pi(n; q, a)` bound.
3. **Mertens-type sums**: `sum_{q<y} 1/(q-1)` and `sum_{q<y} log q/(q-1)`
   against `log log y` / `log y`. The desk has `Mertens*` modules
   (`MertensAbelBridge`, `MertensSmallRangeCert`) for `sum 1/p`, which is the
   same shape.
4. **Penalty domination**: `penalty (n - p) y <= sum_{q | n-p, q<y} (1 - log q / log y)`,
   elementary from the definition (`factorization.sum` restricted to primes).

Pieces 1, 3, 4 are within reach of the existing published material. Piece 2 is
the real analytic work (a Buchstab/Brun-Titchmarsh average), estimated weeks of
formalisation even reusing the large-sieve modules.

## r = 4 branch: not reachable this way

`docs/SIEVE_GAP.md` shows the Richert budget for `r = 4` is infeasible:
`min (b + lam) = 5.0615 > 5`, and even at sieve level `b = 2` one needs
`lam >= 3.107 > 3`. Closing `r = 4` requires a Chen-strength parity-breaking
argument (the desk's own `CentralPrimeAlmostPrimeSeven`, a weaker `Omega <= 7`
statement on a different sequence, is a 1,005,916-byte development).

## Consequence

The claim is held (lease on `gb-mertens`, branch
`goldbach/L-goldbach-finite-rough-four-fourteen/2566be18`) but the frozen
statement cannot be submitted within any reasonable horizon: one of its two
conjuncts (the `n < exp (exp (19/5))` one) needs new research-level sieve
theory. The `r = 14` machinery above is reusable for any later, weaker `n - p`
task the desk may publish.