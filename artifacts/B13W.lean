import Conjectures.Goldbach.B13FPrime

/-!
# B13：`w` 的规模界

`w n i = (∑_{d | i.1, U n < d} μ d) · FPrime (PL n) i.2`，实数和的复强转。
用 |μ| ≤ 1、除数个数 ≤ i.1 和 `FPrime` 的规模界，得到
`‖w n i‖ ≤ i.1 · (i.2 + 1) · log i.2`。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- `w` 的规模界。 -/
theorem norm_w_le (n : ℕ) {i : ℕ × ℕ} (hi : 0 < i.2) :
    ‖w n i‖ ≤ (i.1 : ℝ) * (((i.2 : ℝ) + 1) * Real.log (i.2 : ℝ)) := by
  unfold w
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcard : ((Nat.divisors i.1).filter (fun d => U n < d)).card ≤ i.1 := by
    calc ((Nat.divisors i.1).filter (fun d => U n < d)).card
        ≤ (Nat.divisors i.1).card := Finset.card_filter_le _ _
      _ ≤ i.1 := Nat.card_divisors_le_self i.1
  have h1 : |∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), (μ d : ℝ)| ≤ (i.1 : ℝ) := by
    calc |∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), (μ d : ℝ)|
        ≤ ∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), |(μ d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Nat.divisors i.1).filter (fun d => U n < d), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro d hd
          exact abs_M_le_one d
      _ = ((((Nat.divisors i.1).filter (fun d => U n < d)).card : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (i.1 : ℝ) := by exact_mod_cast hcard
  have h2 : ‖(FPrime (PL n) i.2 : ℂ)‖ ≤ ((i.2 : ℝ) + 1) * Real.log (i.2 : ℝ) :=
    norm_FPrime_le (PL n) hi
  exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg i.1)

end B13
