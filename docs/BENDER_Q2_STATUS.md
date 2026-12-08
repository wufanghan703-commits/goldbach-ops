# Bender n = 3, q ≡ 2 (mod 3): status and obstruction

## Verified

- `BenderN2.bender_two_statement` covers `n = 2` for every odd prime field (`Q = 0`).
- `BenderN3.bender_three_q1` covers `n = 3` when `3 ∣ q - 1` and `q ≥ 11`.
- `BenderCnt` provides the finite-field counting lemmas.

## Empirical scan (2026-12-09)

Script `leanenv/q2scan.py`: for each prime `q ≡ 2 (mod 3)`, enumerate all `q^3`
monic cubics `f` and check whether some `(B, Cc)` makes
`g = X^3 + (a-1)X^2 + BX + Cc` root-free and
`h = X^2 + (b-B)X + (c-Cc)` irreducible (`discr` nonsquare).

Tested: q = 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101.
Result: **zero failures** in every case.

## Obstruction to an elementary proof

Since `q ≡ 2 (mod 3)`, `gcd(3, q-1) = 1`, so `x ↦ x^3` is a bijection of `F_q`.
Every element is a cube, so the pigeonhole used for `q ≡ 1 (mod 3)` (non-cubes
versus non-squares) collapses.

Normal form: put `α = (1-a)/3`. Choosing `B = 3α^2` gives
`g(x) = (x-α)^3 + (c - v + α^3)`, so `g` has a root for every `v`
(cubing is onto). Any other choice leaves a nonzero `(B - 3α^2)(x-α)` term and
the root-avoidance condition becomes a genuinely cubic value-set problem.

## Consequence

`n = 3` is proved only for `q ≡ 1 (mod 3)`. The `q ≡ 2 (mod 3)` case needs
either a new elementary construction or Bender's function-field/Chebotarev
machinery (arXiv:0809.4381, Sections 2-3), which is not available in Mathlib.

Community PR with the verified slices:
https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/pull/423

## Update (2026-12-09): the elementary counting route is ruled out

For `q ≡ 2 (mod 3)`, put `α = (1-a)/3` and pass to `y = x - α`. Choosing the
X-coefficient of `h` as `u = b + s` makes

`g(x) = y^3 + k y + γ`,  `k = 3α^2 + 2(a-1)α - s`,

and as `s` ranges, `k` ranges over all of `F_q`. The root-avoidance condition is
`v ∉ Im(y^3 + k y + γ)` and irreducibility of `h` is `u^2 - 4v` nonsquare.

A brute-force scan of `min_k |Im(x^3 + k x)|` for every `q ≡ 2 (mod 3)`, `q ≤ 197`
gives the value

`|Im(x^3 + k x)| = (2q - 1)/3`   (minimal, attained at `k = 1`),

which is **strictly larger** than `(q-1)/2` for every such `q`. Hence the
"complement of the image meets the nonsquare set" pigeonhole cannot close the
argument: the remaining count is a cubic character sum (Weil/Bender), not an
elementary inequality.

Conclusion unchanged: `q ≡ 2 (mod 3)` needs the function-field/Chebotarev
machinery of Bender (arXiv:0809.4381, Sections 2-3).
