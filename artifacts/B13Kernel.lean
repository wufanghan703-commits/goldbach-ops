import Conjectures.Goldbach.B13Defs

/-!
# B13：核函数量级（E 与 geo）

- `E x = exp(2πix·I)` 的模为 1（`norm_E`）。
- `geo g a b t = ∑_{s ∈ Ioc a b} E (g s t)`，每项模 1，故 `‖geo‖ ≤ #(Ioc a b)`（`norm_geo_le`）。

`ramp`/`symmetric` 的 |·| ≤ 1/2、≤ 1 界在 `B13Kernel2.lean`（分步做）。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- `E` 的模恒为 1。 -/
theorem norm_E (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

/-- `geo` 的模不超过项数 `#(Ioc a b)`。 -/
theorem norm_geo_le (g a b : ℕ) (t : ℝ) : ‖geo g a b t‖ ≤ ((Finset.Ioc a b).card : ℝ) := by
  unfold geo
  refine le_trans (norm_sum_le _ _) ?_
  have h : ∀ s ∈ Finset.Ioc a b, ‖E (((g * s : ℕ) : ℝ) * t)‖ ≤ (1 : ℝ) := by
    intro s hs
    rw [norm_E]
  calc ∑ s ∈ Finset.Ioc a b, ‖E (((g * s : ℕ) : ℝ) * t)‖
      ≤ ∑ s ∈ Finset.Ioc a b, (1 : ℝ) := Finset.sum_le_sum h
    _ = ((Finset.Ioc a b).card : ℝ) := by simp

end B13
