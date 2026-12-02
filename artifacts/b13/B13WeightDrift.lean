import Mathlib

/-!
# b13: how far the row weight can move between two targets

The row weight of the frozen statement is

`w n i = (∑ d | i.1, U n < d, μ d) * FPrime (PL n) i.2`

(see `B13ResidualPointConcentration`).  The second factor only sees `PL n`;
the first factor only sees which divisors of `i.1` exceed `U n`.  Hence the
weight change between `n` and `m` is exactly the divisor sum over the window
`(U n, U m]`, and it is bounded by the width of that window.
-/

open Finset

namespace B13WeightDrift

/-- The divisor part of the weight only depends on `U` through the window
`(U n, U m]`. -/
theorem sum_divisors_filter_diff {U : ℕ → ℕ} {n m a : ℕ} (hle : U n ≤ U m) :
    (∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), (ArithmeticFunction.moebius d : ℝ))
      - (∑ d ∈ (Nat.divisors a).filter (fun d => U m < d), (ArithmeticFunction.moebius d : ℝ))
      = ∑ d ∈ ((Nat.divisors a).filter (fun d => U n < d)) \
            ((Nat.divisors a).filter (fun d => U m < d)), (ArithmeticFunction.moebius d : ℝ) := by
  have hsub : (Nat.divisors a).filter (fun d => U m < d)
      ⊆ (Nat.divisors a).filter (fun d => U n < d) := by
    intro d hd
    rw [Finset.mem_filter] at hd ⊢
    exact ⟨hd.1, lt_of_le_of_lt hle hd.2⟩
  have h := Finset.sum_sdiff (f := fun d => (ArithmeticFunction.moebius d : ℝ)) hsub
  linarith [h]

/-- Quantitative form: the divisor part of the weight moves by at most the
window width `U m - U n`. -/
theorem abs_sum_divisors_filter_diff_le {U : ℕ → ℕ} {n m a : ℕ} (hle : U n ≤ U m) :
    |(∑ d ∈ (Nat.divisors a).filter (fun d => U n < d), (ArithmeticFunction.moebius d : ℝ))
      - (∑ d ∈ (Nat.divisors a).filter (fun d => U m < d), (ArithmeticFunction.moebius d : ℝ))|
      ≤ ((U m - U n : ℕ) : ℝ) := by
  rw [sum_divisors_filter_diff hle]
  set T : Finset ℕ := ((Nat.divisors a).filter (fun d => U n < d)) \
    ((Nat.divisors a).filter (fun d => U m < d)) with hT
  calc |∑ d ∈ T, (ArithmeticFunction.moebius d : ℝ)|
      ≤ ∑ d ∈ T, |(ArithmeticFunction.moebius d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ T, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun d _ => ?_)
        have h : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one (n := d)
        have h' : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h
        simpa using h'
    _ = (T.card : ℝ) := by simp
    _ ≤ ((U m - U n : ℕ) : ℝ) := by
        have hsub : T ⊆ Finset.Ioc (U n) (U m) := by
          intro d hd
          rw [hT, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hd
          have hUm : ¬ U m < d := fun hlt => hd.2 ⟨hd.1.1, hlt⟩
          exact Finset.mem_Ioc.mpr ⟨hd.1.2, not_lt.mp hUm⟩
        have := Finset.card_le_card hsub
        have hcard : (Finset.Ioc (U n) (U m)).card = U m - U n := by simp
        rw [hcard] at this
        exact_mod_cast this

end B13WeightDrift