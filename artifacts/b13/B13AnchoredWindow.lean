import Mathlib
import Conjectures.Goldbach.B13AnchoredTarget

namespace B13AnchoredWindow

open Finset

noncomputable def avgf (f : ℕ → ℂ) (n H : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (H + 1), f (n + 2 * j)) / (H + 1)

set_option maxHeartbeats 4000000 in
theorem norm_le_avg_add_mean (f : ℕ → ℂ) (n H : ℕ) :
    ‖f n‖ ≤ ‖avgf f n H‖ +
      (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖) / (H + 1) := by
  have hdecomp : f n = avgf f n H + (f n - avgf f n H) := by ring
  have hc : ‖(((H + 1 : ℕ) : ℂ))‖ = ((H + 1 : ℕ) : ℝ) := by
    simpa using Complex.norm_natCast (H + 1)
  have hstep : ‖f n - avgf f n H‖ ≤
      (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖) / (H + 1) := by
    have h1 : f n - avgf f n H =
        (∑ j ∈ Finset.range (H + 1), (f n - f (n + 2 * j))) / ((H + 1 : ℕ) : ℂ) := by
      simp only [avgf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      push_cast
      field_simp
    rw [h1]
    calc ‖(∑ j ∈ Finset.range (H + 1), (f n - f (n + 2 * j))) / ((H + 1 : ℕ) : ℂ)‖
        = ‖(∑ j ∈ Finset.range (H + 1), (f n - f (n + 2 * j)))‖ /
            ‖((H + 1 : ℕ) : ℂ)‖ := norm_div _ _
      _ = ‖(∑ j ∈ Finset.range (H + 1), (f n - f (n + 2 * j)))‖ / ((H + 1 : ℕ) : ℝ) := by
            rw [hc]
      _ ≤ (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖) / ((H + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖) / (H + 1) := by
            rw [Nat.cast_add, Nat.cast_one]
  calc ‖f n‖ = ‖avgf f n H + (f n - avgf f n H)‖ := congrArg norm hdecomp
    _ ≤ ‖avgf f n H‖ + ‖f n - avgf f n H‖ := norm_add_le _ _
    _ ≤ ‖avgf f n H‖ + (∑ j ∈ Finset.range (H + 1), ‖f n - f (n + 2 * j)‖) / (H + 1) :=
        by linarith [hstep]

end B13AnchoredWindow
