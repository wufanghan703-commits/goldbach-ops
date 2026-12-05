import Mathlib
import Conjectures.Goldbach.B13AnchoredWindow
import Conjectures.Goldbach.B13AnchoredMean
import Conjectures.Goldbach.B13AnchoredCauchy

namespace B13AnchoredWindow

open Finset

theorem sum_sq_div_eq (f : ℕ → ℂ) (n H : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2) / (n : ℝ) ^ 2 / (H + 1)
      = B13Anchored.Df f n H := by
  unfold B13Anchored.Df
  congr 1
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ => by rw [div_pow])

theorem norm_le_avg_add_n_sqrt (f : ℕ → ℂ) {n H : ℕ} (hn : 0 < n) :
    ‖f n‖ ≤ ‖avgf f n H‖ + (n : ℝ) * Real.sqrt (B13Anchored.Df f n H) := by
  have h := norm_le_avg_add_sqrt f n H
  have hD := sum_sq_div_eq f n H hn
  have hrsqrt : Real.sqrt ((∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2)
        / (H + 1)) = (n : ℝ) * Real.sqrt (B13Anchored.Df f n H) := by
    conv_lhs => rw [show (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2) / (H + 1)
        = ((∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2) / (n : ℝ) ^ 2 / (H + 1))
            * (n : ℝ) ^ 2 from by field_simp]
    conv_lhs => rw [hD, mul_comm (B13Anchored.Df f n H) ((n : ℝ) ^ 2)]
    rw [Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq (Nat.cast_nonneg n), mul_comm]
  linarith [h, hrsqrt]

theorem norm_le_avg_add_of_Df_le (f : ℕ → ℂ) {n H : ℕ} {δ : ℝ} (hn : 0 < n)
    (hD : B13Anchored.Df f n H ≤ δ) :
    ‖f n‖ ≤ ‖avgf f n H‖ + (n : ℝ) * Real.sqrt δ := by
  have h : ‖f n‖ ≤ ‖avgf f n H‖ + (n : ℝ) * Real.sqrt (B13Anchored.Df f n H) :=
    norm_le_avg_add_n_sqrt f hn
  have hs : Real.sqrt (B13Anchored.Df f n H) ≤ Real.sqrt δ := Real.sqrt_le_sqrt hD
  have hmul : (n : ℝ) * Real.sqrt (B13Anchored.Df f n H) ≤ (n : ℝ) * Real.sqrt δ :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  linarith [h, hmul]

end B13AnchoredWindow