import Mathlib
import Conjectures.Goldbach.RoughPenalty

/-!
# The `r = 14` conjunct of the rough-even task, reduced to one penalty budget

Everything analytic has been pushed into a single hypothesis `hpen`: the total
Richert penalty over the shifted primes is below `7.57 * |primeSet n|`. Under it,
the `r = 14` conclusion of `L-goldbach-finite-rough-four-fourteen` holds for every
even `n < exp (exp 5)` (the `r = 4` conjunct of the statement is not touched here).
-/

namespace RoughWeight

open Finset

theorem two_mem_primeSet {n : ℕ} (hn : 4 ≤ n) : 2 ∈ primeSet n := by
  simp only [primeSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨⟨by omega, Nat.prime_two⟩, by omega⟩

theorem card_primeSet_pos {n : ℕ} (hn : 4 ≤ n) : 0 < (primeSet n).card :=
  Finset.card_pos.mpr ⟨2, two_mem_primeSet hn⟩

theorem exp_five_lt : Real.exp 5 < (148.6 : ℝ) := by
  have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
    have := Real.exp_nat_mul 5 1
    simpa using this
  rw [h5]
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ h1 (by positivity) (n := 5) (by norm_num)
  have hnum : (2.7182818286 : ℝ) ^ 5 < 148.6 := by norm_num
  linarith

theorem log_lt_exp_five {n : ℕ} (hn : 4 ≤ n)
    (hr : (n : ℝ) < Real.exp (Real.exp 5)) : Real.log (n : ℝ) < Real.exp 5 :=
  (Real.log_lt_iff_lt_exp (by exact_mod_cast (by omega : 0 < n))).mpr hr

theorem pen_log_div_le {n : ℕ} (hn : 4 ≤ n) (hr : (n : ℝ) < Real.exp (Real.exp 5))
    {p : ℕ} (hp : p ∈ primeSet n) :
    Real.log ((n - p : ℕ) : ℝ) / Real.log (Real.exp 20) ≤ (7.43 : ℝ) := by
  obtain ⟨-, -, h2⟩ := mem_primeSet hp
  have hlogy : Real.log (Real.exp 20) = 20 := Real.log_exp 20
  rw [hlogy]
  have hle : ((n - p : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hsub : n - p ≤ n := Nat.sub_le n p
    exact_mod_cast hsub
  have hpos : (0 : ℝ) < ((n - p : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - p)
  have hlog_le : Real.log ((n - p : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hpos hle
  have hlog_n : Real.log (n : ℝ) < Real.exp 5 := log_lt_exp_five hn hr
  have hexp5 : Real.exp 5 < (148.6 : ℝ) := exp_five_lt
  have : Real.log ((n - p : ℕ) : ℝ) < 148.6 := by linarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
  linarith

/-- The `r = 14` conclusion of the frozen statement, under the single penalty
budget hypothesis. -/
theorem finiteRoughFourteen_of_penalty_bound
    (hpen : ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
      (∑ p ∈ primeSet n, GoldbachRichert.penalty (n - p) (Real.exp 20))
        < ((primeSet n).card : ℝ) * (7.57 : ℝ))
    {n : ℕ} (hn : 4 ≤ n) (he : Even n) (hr : (n : ℝ) < Real.exp (Real.exp 5)) :
    ∃ p ∈ primeSet n, (n - p).primeFactorsList.length ≤ 14 := by
  have hbudget : (7.43 : ℝ) + 7.57 ≤ (14 : ℝ) + 1 := by norm_num
  exact exists_length_le_of_penalty_bound (card_primeSet_pos hn) (by norm_num)
    (fun p hp => pen_log_div_le hn hr hp) hbudget (hpen n hn he hr)

end RoughWeight
