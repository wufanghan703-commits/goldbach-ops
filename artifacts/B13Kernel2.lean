import Conjectures.Goldbach.B13Defs

/-!
# B13：`ramp` 与 `symmetric` 的量级

`ramp m r = (m-1)/(2m) - (r mod m)/m ∈ [-1/2, 1/2]`，故 `|symmetric| ≤ 1`。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- `ramp` 的绝对值不超过 `1/2`。 -/
theorem abs_ramp_le_half (m : ℕ) (r : ℤ) : |ramp m r| ≤ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp [ramp]
  · have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmpos2 : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hz0 : (0 : ℝ) ≤ (((r % (m : ℤ) : ℤ) : ℝ)) := by
      have h := Int.emod_nonneg r (by exact_mod_cast (ne_of_gt hm) : (m : ℤ) ≠ 0)
      exact_mod_cast h
    have hz1 : (((r % (m : ℤ) : ℤ) : ℝ)) ≤ (m : ℝ) - 1 := by
      have hlt := Int.emod_lt_of_pos r (by exact_mod_cast hm : (0 : ℤ) < (m : ℤ))
      have hle : (r % (m : ℤ) : ℤ) ≤ (m : ℤ) - 1 := Int.le_sub_one_of_lt hlt
      exact_mod_cast hle
    have hrw : ramp m r = (((m : ℝ) - 1) - 2 * (((r % (m : ℤ) : ℤ) : ℝ))) / (2 * (m : ℝ)) := by
      unfold ramp
      field_simp
    rw [hrw, abs_div, abs_of_pos hmpos2, div_le_iff₀ hmpos2]
    have hR : (1 / 2 : ℝ) * (2 * (m : ℝ)) = (m : ℝ) := by ring
    rw [hR]
    rw [abs_le]
    constructor <;> nlinarith

/-- 两个 `ramp` 之和的绝对值不超过 1。 -/
theorem abs_add_ramp_le (a b : ℝ) (ha : |a| ≤ (1 / 2 : ℝ)) (hb : |b| ≤ (1 / 2 : ℝ)) :
    |a + b| ≤ 1 := by
  calc |a + b| ≤ |a| + |b| := abs_add_le a b
    _ ≤ 1 / 2 + 1 / 2 := by linarith
    _ = 1 := by norm_num

/-- `symmetric` 的绝对值不超过 1。 -/
theorem abs_symmetric_le (n u v p : ℕ) : |symmetric n u v p| ≤ 1 := by
  simp only [symmetric]
  split_ifs with h
  · exact abs_add_ramp_le _ _ (abs_ramp_le_half _ _) (abs_ramp_le_half _ _)
  · simp

end B13
