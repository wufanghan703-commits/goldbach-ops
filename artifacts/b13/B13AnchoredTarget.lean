import Mathlib
import Conjectures.Goldbach.B13AnchoredMean

/-!
# 锚定均方假设 ⇒ 固定起点能量小

若对每个充分大的偶数 `n`，窗口 `j ≤ √n` 的均方位移 `D_f(n,√n) → 0`，
且同一窗口的能量均值 `mean_f(n,√n) → 0`，则 `(‖f n‖/n)^2 → 0`（沿偶数）。
-/

namespace B13Anchored

variable {f : ℕ → ℂ}

theorem meanf_nonneg (n H : ℕ) : 0 ≤ meanf f n H := by
  unfold meanf
  apply div_nonneg
  · exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  · positivity

theorem energy_small_of_anchoredD
    (hD : ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → Df f n n.sqrt ≤ δ)
    (hmean : ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → meanf f n n.sqrt ≤ δ)
    {e : ℝ} (he : 0 < e) :
    ∃ N, ∀ n ≥ N, Even n → (‖f n‖ / (n:ℝ))^2 ≤ meanf f n n.sqrt + e := by
  obtain ⟨N1, h1⟩ := hD (e/40) (by positivity)
  obtain ⟨N2, h2⟩ := hmean (e/40) (by positivity)
  refine ⟨max N1 N2, ?_⟩
  intro n hn hne
  have hDn : Df f n n.sqrt ≤ e/40 := h1 n (le_trans (le_max_left _ _) hn) hne
  have hMn : meanf f n n.sqrt ≤ e/40 := h2 n (le_trans (le_max_right _ _) hn) hne
  have hM0 : 0 ≤ meanf f n n.sqrt := meanf_nonneg n n.sqrt
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    simp only [Nat.cast_zero, div_zero, pow_two, mul_zero]
    linarith
  · have hbound := energy_le f (n := n) (H := n.sqrt) hnpos (Nat.sqrt_le_self n)
    linarith

end B13Anchored