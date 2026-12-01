import Conjectures.Goldbach.B13Defs

/-!
# B13 分解引理：S1（拆分恒等式）、S2（三角不等式）、均值/能量基本性质

对应任务 `L-goldbach-b13-residual-point-concentration` 的冻结语句分解。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- S1: `residual` 的四分量加法拆分（定义展开）。 -/
theorem residual_def (n : ℕ) :
    residual n = (farCount n + insideHigh n) + (outsideLow n + outsideHigh n) := rfl

/-- S2: `‖residual n‖` 被四个分量的范数之和控制。 -/
theorem norm_residual_le (n : ℕ) :
    ‖residual n‖ ≤ ‖farCount n‖ + ‖insideHigh n‖ + ‖outsideLow n‖ + ‖outsideHigh n‖ := by
  rw [residual_def]
  calc ‖(farCount n + insideHigh n) + (outsideLow n + outsideHigh n)‖
      ≤ ‖farCount n + insideHigh n‖ + ‖outsideLow n + outsideHigh n‖ := norm_add_le _ _
    _ ≤ (‖farCount n‖ + ‖insideHigh n‖) + (‖outsideLow n‖ + ‖outsideHigh n‖) := by
        gcongr
        · exact norm_add_le _ _
        · exact norm_add_le _ _
    _ = ‖farCount n‖ + ‖insideHigh n‖ + ‖outsideLow n‖ + ‖outsideHigh n‖ := by ring

/-- `energy` 的定义展开。 -/
theorem energy_def (n : ℕ) : energy n = (‖residual n‖ / (n : ℝ)) ^ 2 := rfl

/-- `mean` 的定义展开。 -/
theorem mean_def (n H : ℕ) :
    mean n H = (∑ j ∈ Finset.range (H + 1), energy (n + 2 * j)) / ((H + 1 : ℕ) : ℝ) := rfl

/-- 窗口长度 1 的均值就是点值。 -/
theorem mean_zero (n : ℕ) : mean n 0 = energy n := by
  unfold mean
  simp

/-- S3 的形式化接口：若四个分量各有界 `B₁..B₄`，则 `‖residual n‖` 有界。 -/
theorem norm_residual_le_of_component_bounds (n : ℕ) {B₁ B₂ B₃ B₄ : ℝ}
    (h₁ : ‖farCount n‖ ≤ B₁) (h₂ : ‖insideHigh n‖ ≤ B₂)
    (h₃ : ‖outsideLow n‖ ≤ B₃) (h₄ : ‖outsideHigh n‖ ≤ B₄) :
    ‖residual n‖ ≤ B₁ + B₂ + B₃ + B₄ := by
  have h := norm_residual_le n
  linarith

/-- 由残差界推出能量界：`energy n ≤ (B/n)^2`。 -/
theorem energy_le_of_norm_le (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (h : ‖residual n‖ ≤ B) :
    energy n ≤ (B / (n : ℝ)) ^ 2 := by
  rw [energy_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2 : ‖residual n‖ / (n : ℝ) ≤ B / (n : ℝ) := by
    gcongr
  have hnn : (0 : ℝ) ≤ ‖residual n‖ / (n : ℝ) := div_nonneg (norm_nonneg _) hn
  nlinarith [h2, hnn, div_nonneg hB hn]

end B13
