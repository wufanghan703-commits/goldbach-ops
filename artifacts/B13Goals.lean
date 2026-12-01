import Conjectures.Goldbach.B13Lemmas

/-!
# B13 目标归约：`target` 等价于“残差次线性”

关键观察：`mean n n.sqrt ≥ 0` 恒成立，因此只要 `energy n → 0`（即 `‖residual n‖ = o(n)`），
就有 `energy n ≤ mean n n.sqrt + e` 对足够大的 `n` 成立。
本文件把冻结目标严格归约为四个分量的次线性（`o(n)`）估计。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- 残差次线性 ⇒ 冻结目标。 -/
theorem target_of_residual_sublinear
    (h : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖residual n‖ < e * (n : ℝ)) :
    target := by
  intro e he
  obtain ⟨N, hN⟩ := h (Real.sqrt e) (Real.sqrt_pos.mpr he)
  refine ⟨max N 1, fun n hn hEven => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hNn : ‖residual n‖ < Real.sqrt e * (n : ℝ) := hN n (le_trans (le_max_left N 1) hn)
  have hquot : ‖residual n‖ / (n : ℝ) < Real.sqrt e := by
    rw [div_lt_iff₀ hnpos]
    simpa [mul_comm] using hNn
  have h0 : 0 ≤ ‖residual n‖ / (n : ℝ) := div_nonneg (norm_nonneg _) (le_of_lt hnpos)
  have hsq : (‖residual n‖ / (n : ℝ)) ^ 2 < e := by
    have h2 : (‖residual n‖ / (n : ℝ)) ^ 2 < (Real.sqrt e) ^ 2 :=
      pow_lt_pow_left₀ hquot h0 (by norm_num : 2 ≠ 0)
    simpa [Real.sq_sqrt (le_of_lt he)] using h2
  have hen : energy n < e := by
    rw [energy_def]
    exact hsq
  have hm : 0 ≤ mean n n.sqrt := mean_nonneg n n.sqrt
  linarith

/-- 四个分量各自次线性 ⇒ 残差次线性。 -/
theorem residual_sublinear_of_components
    (hfar : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖farCount n‖ < e * (n : ℝ))
    (hhigh : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖insideHigh n‖ < e * (n : ℝ))
    (hlow : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖outsideLow n‖ < e * (n : ℝ))
    (hhout : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖outsideHigh n‖ < e * (n : ℝ)) :
    ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖residual n‖ < e * (n : ℝ) := by
  intro e he
  obtain ⟨N1, h1⟩ := hfar (e / 4) (by positivity)
  obtain ⟨N2, h2⟩ := hhigh (e / 4) (by positivity)
  obtain ⟨N3, h3⟩ := hlow (e / 4) (by positivity)
  obtain ⟨N4, h4⟩ := hhout (e / 4) (by positivity)
  refine ⟨max (max (max N1 N2) N3) N4, fun n hn => ?_⟩
  have h1' : ‖farCount n‖ < e / 4 * (n : ℝ) :=
    h1 n (le_trans (le_trans (le_max_left N1 N2) (le_max_left (max N1 N2) N3)) (le_max_left (max (max N1 N2) N3) N4) |> fun hh => le_trans hh hn)
  have h2' : ‖insideHigh n‖ < e / 4 * (n : ℝ) :=
    h2 n (le_trans (le_trans (le_max_right N1 N2) (le_max_left (max N1 N2) N3)) (le_max_left (max (max N1 N2) N3) N4) |> fun hh => le_trans hh hn)
  have h3' : ‖outsideLow n‖ < e / 4 * (n : ℝ) :=
    h3 n (le_trans (le_max_right (max N1 N2) N3) (le_max_left (max (max N1 N2) N3) N4) |> fun hh => le_trans hh hn)
  have h4' : ‖outsideHigh n‖ < e / 4 * (n : ℝ) :=
    h4 n (le_trans (le_max_right (max (max N1 N2) N3) N4) hn)
  have hsum := norm_residual_le n
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- 最终形态：四个分量次线性 ⇒ 冻结目标。 -/
theorem target_of_component_sublinear
    (hfar : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖farCount n‖ < e * (n : ℝ))
    (hhigh : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖insideHigh n‖ < e * (n : ℝ))
    (hlow : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖outsideLow n‖ < e * (n : ℝ))
    (hhout : ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖outsideHigh n‖ < e * (n : ℝ)) :
    target :=
  target_of_residual_sublinear (residual_sublinear_of_components hfar hhigh hlow hhout)

end B13
