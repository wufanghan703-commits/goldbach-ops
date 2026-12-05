import Mathlib
import Conjectures.Goldbach.B13ConditionalKit

/-! `PartDisplacement` is stable under multiplication by a constant. -/

namespace B13Kit

noncomputable section

theorem PartDisplacement.const_mul (c : ℂ) {f : ℕ → ℂ} (hf : PartDisplacement f) :
    PartDisplacement (fun n => c * f n) := by
  intro δ hδ
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    intro n _ he j hj
    simp only [hc, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg n)
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨N, hN⟩ := hf (δ / ‖c‖) (by positivity)
    refine ⟨N, ?_⟩
    intro n hn he j hj
    have b := hN n hn he j hj
    have hnorm : ‖c * f (n + 2 * j) - c * f n‖ = ‖c‖ * ‖f (n + 2 * j) - f n‖ := by
      rw [← mul_sub, norm_mul]
    rw [hnorm]
    calc ‖c‖ * ‖f (n + 2 * j) - f n‖
        ≤ ‖c‖ * (δ / ‖c‖ * (n : ℝ)) := mul_le_mul_of_nonneg_left b (le_of_lt hpos)
      _ = δ * (n : ℝ) := by
          field_simp [ne_of_gt hpos]

end

end B13Kit
