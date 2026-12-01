# `L-goldbach-finite-rough-four-fourteen`: exact reduction and the one missing input

Task statement (registry, `research/gaps.json`, 188 chars):

```lean
∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
  ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 14 ∧
    ((n : ℝ) < Real.exp (Real.exp (19 / 5)) → (n - p).primeFactorsList.length ≤ 4)
```

## What is now proved (`artifacts/RoughOmega.lean`, Mathlib-only, exit 0)

* `RoughOmega.pow_le_prod_of_forall_lt` — if every entry of a list exceeds `y > 0`
  then `y ^ length ≤ prod`;
* `RoughOmega.omega_le_of_rough` — if `m > 0`, every prime factor of `m` exceeds `y`,
  and `m < y ^ (k+1)`, then `Ω m ≤ k` (`Ω m = m.primeFactorsList.length`);
* `RoughOmega.rough_of_forall_prime_not_dvd` — coprimality to every prime `≤ y`
  implies `y`-roughness (the form a sieve produces);
* `RoughOmega.Task.finiteRoughFourFourteen_of_pointwise` — the **exact task statement**
  follows from one pointwise input plus two numeric cut-offs:
  * `hpoint : ∀ n, 4 ≤ n → Even n → (n : ℝ) < exp (exp 5) → ∃ p, p.Prime ∧ 2 ≤ n - p ∧
    (∀ q, q.Prime → q ≤ 42043 → ¬ q ∣ (n - p))`;
  * `exp (exp 5) < 42043 ^ 15` (Python: `2.851e64 < 2.268e69`);
  * `exp (exp (19/5)) < 7681 ^ 5` (Python: `2.591e19 < 2.674e19`).

So no wheel or table construction is missing: the only gap is `hpoint`.

## The missing input, stated exactly

```lean
∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
  ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧ (∀ q : ℕ, q.Prime → q ≤ 42043 → ¬ q ∣ (n - p))
```

i.e. every even `n < 2.851e64` has a prime `p ≤ n - 2` with `n - p` coprime to
`P(42043) = ∏_{q ≤ 42043} q`. Equivalently: `n` has a prime within `n - 2` whose
distance from `n` is `42043`-rough.

## Why the existing FR machinery cannot supply it

* `FiniteRoughFourteenFortyseven` (5,302 B) uses a 210-wheel plus a 4-moduli / 5-candidate
  pigeonhole; `FiniteRoughTenThirtythree` (187,785 B) uses `largeCandidate`
  (wheel `79`, valid from `n ≥ 19,495,926,505`) plus a 210-wheel table on
  `22 ≤ n < 19,495,926,505`.
* A `P_k` wheel bound needs `y^k > n`, hence `y > 7.6e3` for `Ω ≤ 4` at `n < 2.6e19`
  and `y > 1.9e4` for `Ω ≤ 14` at `n < 1.4e64` — five orders of magnitude beyond `79`.
  A covering/table certificate at that wheel would need modulus `≈10^3300`.
* The crude mean-sieve transfer (Cauchy–Schwarz on `∑_{n-p} 2^{Ω(n-p)}`) requires
  `2^{k+1} > 2 ln n (1 + ln n)`, which only yields `k ≥ 15` at `1.4e64` and `k ≥ 12`
  at `2.6e19` — worse than the target in both ranges.

Conclusion: the task needs a genuine lower-bound sieve (P₄-grade, e.g. BKLNW-style
explicit verification or a weighted-sieve construction), not a new wheel. The reduction
above makes that the *only* remaining obligation.
