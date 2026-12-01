import Conjectures.Goldbach.B13Lemmas

/-!
# B13：点值与窗口均值的关系

`mean n H` 是 `energy (n+2j)`（`0 ≤ j ≤ H`）的算术平均。由于 `j = 0` 项就是 `energy n`，
点值不超过 `(H+1)` 倍的均值。这条不等式说明 `target`（点值 ≤ 均值 + e）本质上是
“能量不在单点集中”的陈述，而不是自动成立的。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- 点值不超过窗口和。 -/
theorem energy_le_sum_range (n H : ℕ) :
    energy n ≤ ∑ j ∈ Finset.range (H + 1), energy (n + 2 * j) := by
  have h0 : (0 : ℕ) ∈ Finset.range (H + 1) := Finset.mem_range.mpr (Nat.succ_pos H)
  have hnonneg : ∀ j ∈ Finset.range (H + 1), (0 : ℝ) ≤ energy (n + 2 * j) := by
    intro j hj
    exact energy_nonneg (n + 2 * j)
  have hle := Finset.single_le_sum hnonneg h0
  simpa using hle

/-- 点值不超过 `(H+1)` 倍窗口均值。 -/
theorem energy_le_mul_mean (n H : ℕ) :
    energy n ≤ ((H + 1 : ℕ) : ℝ) * mean n H := by
  unfold mean
  have hH : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by
    have : (0 : ℕ) < H + 1 := Nat.succ_pos H
    exact_mod_cast this
  rw [mul_div_assoc']
  rw [le_div_iff₀ hH]
  have hle := energy_le_sum_range n H
  calc energy n * ((H + 1 : ℕ) : ℝ)
      ≤ (∑ j ∈ Finset.range (H + 1), energy (n + 2 * j)) * ((H + 1 : ℕ) : ℝ) := by
        exact mul_le_mul_of_nonneg_right hle (le_of_lt hH)
    _ = ((H + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (H + 1), energy (n + 2 * j) := by ring

end B13
