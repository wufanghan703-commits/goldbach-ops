import Mathlib
import ResearchSupport.Numerics.ApPsiBmorSqrt

open scoped BigOperators
open ResearchSupport.Numerics

theorem Conjectures.Cuts.Task1a48fa1ee6c0b5b7e670fcb6 : ∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x11 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3 := by
  intro x1 x2 x3 h1 h2 h3 h5 h6 h7 h8
  have hq1 : 1 ≤ x1 := by omega
  have hq5 : x1 ≤ 10 ^ 5 := by omega
  have hx1 : (1 : ℝ) ≤ (x3 : ℝ) := by
    have : (1 : ℕ) ≤ x3 := by omega
    exact_mod_cast this
  have hx13 : (x3 : ℝ) ≤ (10 : ℝ) ^ 13 := by
    have : (x3 : ℕ) ≤ 10 ^ 13 := by omega
    exact_mod_cast this
  have h := bmobr_thm1_9_blanket x1 x2 (x3 : ℝ) (by omega) (by omega) h6 hx1 hx13
  rw [psiAP_nat_filter] at h
  have hle : (1.745 : ℝ) * Real.sqrt (x3 : ℝ) ≤ 4 * Real.sqrt (x3 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (x3 : ℝ)]
  exact le_trans h hle