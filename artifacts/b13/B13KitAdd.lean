import Mathlib
import Conjectures.Goldbach.B13ConditionalKit

/-! Closure of `PartDisplacement` under addition: lets row-level bounds be combined. -/

namespace B13Kit

noncomputable section

theorem PartDisplacement.add {f g : ℕ → ℂ} (hf : PartDisplacement f) (hg : PartDisplacement g) :
    PartDisplacement (fun n => f n + g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by linarith)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by linarith)
  refine ⟨max N1 N2, ?_⟩
  intro n hn he j hj
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have b1 := h1 n hn1 he j hj
  have b2 := h2 n hn2 he j hj
  have hnorm :
      ‖(f (n + 2 * j) + g (n + 2 * j)) - (f n + g n)‖
        = ‖(f (n + 2 * j) - f n) + (g (n + 2 * j) - g n)‖ := by
    congr 1
    ring
  rw [hnorm]
  calc ‖(f (n + 2 * j) - f n) + (g (n + 2 * j) - g n)‖
      ≤ ‖f (n + 2 * j) - f n‖ + ‖g (n + 2 * j) - g n‖ := norm_add_le _ _
    _ ≤ δ / 2 * (n : ℝ) + δ / 2 * (n : ℝ) := by linarith
    _ = δ * (n : ℝ) := by ring

end

end B13Kit
