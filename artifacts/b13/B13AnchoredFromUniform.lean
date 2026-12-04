import Mathlib
import Conjectures.Goldbach.B13AnchoredIff
import Conjectures.Goldbach.B13DisplacementEnergy

/-!
# 逐点一致位移 ⇒ 锚定均方位移
-/

namespace B13Anchored

open Finset

theorem DfSmall_of_displacementSmall (f : ℕ → ℂ)
    (h : GoldbachB13Energy.DisplacementSmall f) : DfSmall f := by
  intro δ hδ
  have hs : (0:ℝ) < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  obtain ⟨N, hN⟩ := h (Real.sqrt δ) hs
  refine ⟨max N 1, fun n hn hne => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn0
  have hkey : ∀ j ∈ range (n.sqrt + 1),
      (‖f n - f (n + 2*j)‖ / (n:ℝ))^2 ≤ δ := by
    intro j hj
    have hjH : j ≤ n.sqrt := by
      have := mem_range.mp hj
      omega
    have hb : ‖f n - f (n + 2*j)‖ ≤ Real.sqrt δ * (n:ℝ) := by
      rw [norm_sub_rev]
      exact hN n (by omega) hne j hjH
    have hdiv : ‖f n - f (n + 2*j)‖ / (n:ℝ) ≤ Real.sqrt δ := by
      rw [div_le_iff₀ hnR]
      linarith
    have h0 : (0:ℝ) ≤ ‖f n - f (n + 2*j)‖ / (n:ℝ) := by positivity
    have hsq := pow_le_pow_left₀ h0 hdiv 2
    rwa [Real.sq_sqrt (le_of_lt hδ)] at hsq
  have hsum : ∑ j ∈ range (n.sqrt + 1), (‖f n - f (n + 2*j)‖ / (n:ℝ))^2
      ≤ ((n.sqrt + 1 : ℕ) : ℝ) * δ := by
    calc ∑ j ∈ range (n.sqrt + 1), (‖f n - f (n + 2*j)‖ / (n:ℝ))^2
        ≤ ∑ j ∈ range (n.sqrt + 1), δ := sum_le_sum hkey
      _ = ((n.sqrt + 1 : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum' : ∑ j ∈ range (n.sqrt + 1), (‖f n - f (n + 2*j)‖ / (n:ℝ))^2
      ≤ ((n.sqrt : ℝ) + 1) * δ := by
    simpa [Nat.cast_add_one] using hsum
  unfold Df
  have hH1 : (0:ℝ) < ((n.sqrt : ℝ) + 1) := by positivity
  exact (div_le_iff₀ hH1).mpr (by simpa [mul_comm] using hsum')

end B13Anchored