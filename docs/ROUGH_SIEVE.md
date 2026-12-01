# RoughSieve.lean — the task reduced to sift nonemptiness

`Conjectures.Goldbach.RoughSieve` (imports Mathlib only, exit 0 in 375 s under Lean 4.36.0):

* `sift n z = {p ≤ n : p prime, 2 ≤ n − p, n − p has no prime factor < z}`
* `omega_le_of_no_prime_factor_lt`: `0 < s`, `s < y^(r+1)`, no prime factor of `s` below `y` ⇒ `Ω s ≤ r`
* `pow_le_prod_of_forall_le`: `(∀ a ∈ l, y ≤ a) → y^length ≤ prod l`
* `exists_prime_omega_le_of_sift_nonempty`: nonempty `sift n y` and `n ≤ y^(r+1)` give the task-shaped conclusion
* numeric cuts: `exp 5 < 149`, `exp 45 < 8209^5`, `exp (19/5) < 45`, hence
  `cut14 : exp (exp 5) < 42043^15` and `cut4 : exp (exp (19/5)) < 8209^5`
* `finiteRoughFourFourteen_of_sift (h14) (h4)`: the frozen task statement,
  from sift nonemptiness at `y = 42043` (r = 14) and `y = 8209` (r = 4)

Remaining mathematical input: `sift` nonemptiness for both levels — that is the
weighted (P₄-type) sieve, desk route FR-9017. Everything else is discharged.