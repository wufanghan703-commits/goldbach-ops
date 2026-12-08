# BenderTools: reusable finite-field decomposition lemmas (Lean 4.36.0 / Mathlib)

Single-file, `import Mathlib` only, kernel-verified (`lake env lean` exit 0).

## Namespaces

### `BenderN2` (sum of two irreducibles, n = 2)
- `eq_normal : f.Monic -> f.natDegree = 2 -> f = X^2 + C (f.coeff 1) * X + C (f.coeff 0)`
- `bender_two (hq2 : q ≠ 2) (hf : f.Monic) (hdeg : f.natDegree = 2) :
    ∃ g h, g.Monic ∧ Irreducible g ∧ g.natDegree = 2 ∧ h.Monic ∧ Irreducible h ∧ h.natDegree = 1 ∧ f = g + h`
  (witness: `g = X^2 + C (a-1) X + C (((a-1)^2 - y)/4)`, `h = X + C (c - v)`; `y` a non-square.)
- `bender_two_statement : ∃ Q, ∀ q > Q, Nat.Prime q -> q ≠ 2 -> ∀ f, f.Monic -> f.natDegree = 2 -> ...`

### `BenderN3` (n = 3, primes `q ≥ 11` with `3 ∣ q - 1`)
- `bender_three_q1 (hq : 11 ≤ q) (h3 : 3 ∣ q - 1) (a b c : ZMod q) : ∃ g h, ...`
  with cube-shift construction `α = (1-a)/3`, `β` from the affine pigeonhole.
- `bender_three_of_shift`, `eval_standard`, `quadratic_irreducible_of_discrim_nonsquare`, ...

### `BenderCnt` (counting, any odd prime q)
- `units_card`, `cube_range_card (h3 : 3 ∣ q-1)`, `sq_range_card`
- `card_nonCube`, `card_nonSquare`
- `exists_beta (hq : 11 ≤ q) (h3 : 3 ∣ q-1) (K) : ∃ β, (¬∃v, v^3 = -β) ∧ (¬∃w, w^2 = K + 4β)`
- `inter_nonempty_of_card_add_gt`

## Reuse
Import the file (or copy the namespace you need). For a monic cubic `f = X^3 + aX^2 + bX + c`
over `F_q` with `q ≥ 11` prime and `3 ∣ q - 1`, `bender_three_q1` gives the decomposition.
`q ≡ 2 (mod 3)` is open elementarily — see `docs/BENDER_Q2_ANALYSIS.md`.

## Provenance
Extracted from the desk attempt on `L-goldbach-bender-two-irreducibles`
(commits `e558f59`, `60f5515`); no task-specific statements included.