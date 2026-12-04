import Mathlib
import Conjectures.Goldbach.B13TopDefs
import Conjectures.Goldbach.B13FilterDrop3
import Conjectures.Goldbach.B13SumSplit

/-!
# farCount 的两点位移：按行集 X 拆成 公共行 / 进 / 出 三块
-/

namespace B13FarDisp

open B13D

noncomputable def farRow (n : ℕ) (i : ℕ × ℕ) : ℂ :=
  ∑ j ∈ longLow n, farCountTerm n (u i) (vl j) i j

theorem farCount_eq_sum_rows (n : ℕ) : farCount n = ∑ i ∈ X n, farRow n i := rfl

theorem farCount_displacement_le (n m : ℕ) :
    ‖farCount m - farCount n‖ ≤
      (∑ i ∈ X m ∩ X n, ‖farRow m i - farRow n i‖)
      + (∑ i ∈ X m \ X n, ‖farRow m i‖)
      + (∑ i ∈ X n \ X m, ‖farRow n i‖) := by
  rw [farCount_eq_sum_rows m, farCount_eq_sum_rows n]
  exact norm_sum_sub_sum_le (X m) (X n) (farRow m) (farRow n)

end B13FarDisp