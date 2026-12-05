import Mathlib
import Conjectures.Goldbach.B13AnchoredWindow

namespace B13AnchoredWindow

open Finset

set_option maxHeartbeats 800000 in
theorem norm_le_avg_add_sqrt (f : ℕ → ℂ) (n H : ℕ) :
    ‖f n‖ ≤ ‖avgf f n H‖ +
      Real.sqrt ((∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2) / (H + 1)) := by
  set c : ℝ := ((H + 1 : ℕ) : ℝ) with hcdef
  have hc : 0 < c := by positivity
  set S : ℝ := ∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ with hSdef
  set Q : ℝ := ∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2 with hQdef
  have hS : 0 ≤ S := by rw [hSdef]; exact Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hQ : 0 ≤ Q := by rw [hQdef]; exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hCS : S ^ 2 ≤ c * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (H + 1))
      (f := fun j => ‖f n - f (n + 2 * j)‖)
    have hc2 : ((Finset.range (H + 1)).card : ℝ) = c := by
      simp [hcdef]
    calc S ^ 2 = (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖) ^ 2 := by rw [hSdef]
      _ ≤ ((Finset.range (H + 1)).card : ℝ) *
            ∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2 := by exact_mod_cast h
      _ = c * Q := by rw [hc2, hQdef]
  have hmain : S / c ≤ Real.sqrt (Q / c) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [div_pow]
    field_simp
    nlinarith [hCS]
  calc ‖f n‖ ≤ ‖avgf f n H‖ + S / (H + 1) := by
        simpa [hSdef] using norm_le_avg_add_mean f n H
    _ = ‖avgf f n H‖ + S / c := by simp [hcdef, Nat.cast_add, Nat.cast_one]
    _ ≤ ‖avgf f n H‖ + Real.sqrt (Q / c) := by linarith [hmain]
    _ = ‖avgf f n H‖ +
          Real.sqrt ((∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖ ^ 2) / (H + 1)) := by
        simp [hQdef, hcdef, Nat.cast_add, Nat.cast_one]

end B13AnchoredWindow
