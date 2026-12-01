import Conjectures.Goldbach.B13Lemmas
import Conjectures.Goldbach.B13Goals

/-!
# B13：分量估计的工程化组装

把“四个分量各自受 `e·n/4` 控制”组装成 `residual` 的 `e·n` 界，
再接入 `B13Goals` 的 `target_of_residual_sublinear`。
这样任何解析工作只需对每个分量证明带显式常数的 o(n) 上界。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- 四个分量各自 ≤ e·n/4 时，`residual` 的范数 ≤ e·n。 -/
theorem residual_bound_of_components {n : ℕ} {e : ℝ}
    (h1 : ‖farCount n‖ ≤ e * (n : ℝ) / 4)
    (h2 : ‖insideHigh n‖ ≤ e * (n : ℝ) / 4)
    (h3 : ‖outsideLow n‖ ≤ e * (n : ℝ) / 4)
    (h4 : ‖outsideHigh n‖ ≤ e * (n : ℝ) / 4) :
    ‖residual n‖ ≤ e * (n : ℝ) := by
  have hmain := norm_residual_le n
  have hsum : ‖farCount n‖ + ‖insideHigh n‖ + (‖outsideLow n‖ + ‖outsideHigh n‖) ≤ e * (n : ℝ) := by
    nlinarith [h1, h2, h3, h4]
  linarith [hmain, hsum]

/-- 分量级别的 o(n) ⟹ `target`。 -/
theorem target_of_component_sublinear_explicit
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖farCount n‖ ≤ e * (n : ℝ) / 4 ∧ ‖insideHigh n‖ ≤ e * (n : ℝ) / 4 ∧
      ‖outsideLow n‖ ≤ e * (n : ℝ) / 4 ∧ ‖outsideHigh n‖ ≤ e * (n : ℝ) / 4) :
    target := by
  refine target_of_residual_sublinear ?_
  intro e he
  obtain ⟨N, hN⟩ := h (e / 2) (by linarith)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hNn : N ≤ n := le_trans (Nat.le_max_left N 1) hn
  obtain ⟨h1, h2, h3, h4⟩ := hN n hNn
  have hn1 : 1 ≤ n := le_trans (Nat.le_max_right N 1) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
    exact lt_of_lt_of_le this (by exact_mod_cast hn1)
  have hres : ‖residual n‖ ≤ (e / 2) * (n : ℝ) :=
    residual_bound_of_components (e := e / 2) h1 h2 h3 h4
  nlinarith [hres, hnpos, he]

end B13
