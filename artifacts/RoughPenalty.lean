import Mathlib
import Conjectures.Goldbach.RoughWeight

/-!
# Penalty-budget form of the Richert bridge

The analytic input for the `r = 14` branch of the rough-even task is stated here
as a single explicit inequality: the total Richert penalty over the shifted set
`primeSet n` is below `lam * |primeSet n|`. Then the weighted sum is positive and
`exists_length_le_of_weighted_pos` produces the prime `p` with `Omega (n - p) <= r`.
-/

namespace RoughWeight

open Finset

/-- `sum 1` over `primeSet n` rewritten as a cardinality. -/
theorem sum_one_primeSet (n : ℕ) :
    (∑ _p ∈ primeSet n, (1 : ℝ)) = ((primeSet n).card : ℝ) := by
  simp

/-- The Richert penalty budget implies positivity of the weighted sum. -/
theorem weighted_pos_of_penalty_lt_card {n : ℕ} {y lam : ℝ}
    (hS : 0 < (primeSet n).card)
    (hlam : 0 < lam)
    (hpen : (∑ p ∈ primeSet n, GoldbachRichert.penalty (n - p) y)
      < (primeSet n).card * lam) :
    0 < ∑ p ∈ primeSet n, (1 - GoldbachRichert.penalty (n - p) y / lam) := by
  classical
  have hcard : (0 : ℝ) < ((primeSet n).card : ℝ) := by exact_mod_cast hS
  have hsplit :
      ∑ p ∈ primeSet n, (1 - GoldbachRichert.penalty (n - p) y / lam)
        = ((primeSet n).card : ℝ)
          - (∑ p ∈ primeSet n, GoldbachRichert.penalty (n - p) y) / lam := by
    rw [Finset.sum_sub_distrib, sum_one_primeSet, ← Finset.sum_div]
  rw [hsplit]
  have hlt : (∑ p ∈ primeSet n, GoldbachRichert.penalty (n - p) y) / lam
      < ((primeSet n).card : ℝ) := by
    rw [div_lt_iff₀ hlam]
    linarith
  linarith

/-- Penalty budget ⇒ a shifted prime with few prime factors (the frozen
`primeFactorsList.length` form). -/
theorem exists_length_le_of_penalty_bound {n r : ℕ} {y b lam : ℝ}
    (hS : 0 < (primeSet n).card) (hlam : 0 < lam)
    (hsize : ∀ p ∈ primeSet n, Real.log ((n - p : ℕ) : ℝ) / Real.log y ≤ b)
    (hbudget : b + lam ≤ (r : ℝ) + 1)
    (hpen : (∑ p ∈ primeSet n, GoldbachRichert.penalty (n - p) y)
      < (primeSet n).card * lam) :
    ∃ p ∈ primeSet n, (n - p).primeFactorsList.length ≤ r :=
  exists_length_le_of_weighted_pos (n := n) (r := r) (y := y) (b := b) (lam := lam)
    hlam hsize hbudget (weighted_pos_of_penalty_lt_card hS hlam hpen)

end RoughWeight
