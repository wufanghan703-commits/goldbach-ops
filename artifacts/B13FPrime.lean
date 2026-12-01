import Conjectures.Goldbach.B13Defs
import Conjectures.Goldbach.B13Card

/-!
# B13：`FPrime` 的规模界

`FPrime` 的体使用显式 `Classical.propDecidable` 实例（生成器产物），这里用同一实例
定义被加项 `FTerm`，从而 `FPrime P m = ∑ x ∈ divisorsAntidiagonal m, FTerm P x` 是 `rfl`。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

def FTerm (P : ℕ) (x : ℕ × ℕ) : ℝ :=
  (M x.1 - (if x.1 ≤ P then M x.1 else 0)) *
    @ite ℝ (P < x.2 ∧ Nat.Prime x.2)
      (@instDecidableAnd (P < x.2) (Nat.Prime x.2) (Nat.decLt P x.2) (Classical.propDecidable _))
      (Λ x.2) 0

theorem FPrime_eq_sum (P m : ℕ) :
    FPrime P m = ∑ x ∈ Nat.divisorsAntidiagonal m, FTerm P x := rfl

theorem norm_M_le_one (d : ℕ) : ‖(M d : ℂ)‖ ≤ 1 := by
  have h : |ArithmeticFunction.moebius d| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  have hM : M d = ((ArithmeticFunction.moebius d : ℤ) : ℝ) := rfl
  have hle : |M d| ≤ (1 : ℝ) := by
    rw [hM]
    have h2 := abs_le.mp h
    rw [abs_le]
    exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hle

theorem abs_M_le_one (d : ℕ) : |M d| ≤ (1 : ℝ) := by
  have := norm_M_le_one d
  rwa [Complex.norm_real, Real.norm_eq_abs] at this

theorem abs_FTerm_le_log (P : ℕ) {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ}
    (hx : x ∈ Nat.divisorsAntidiagonal m) : |FTerm P x| ≤ Real.log (m : ℝ) := by
  unfold FTerm
  obtain ⟨hxmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hx2pos : 0 < x.2 := by
    rcases Nat.eq_zero_or_pos x.2 with h | h
    · rw [h, Nat.mul_zero] at hxmul
      exact absurd hxmul.symm (Nat.pos_iff_ne_zero.mp hm)
    · exact h
  have hx2le : (x.2 : ℝ) ≤ (m : ℝ) := by
    have hdvd : x.2 ∣ m := by
      rw [← hxmul]
      exact dvd_mul_left x.2 x.1
    exact_mod_cast Nat.le_of_dvd hm hdvd
  have hlogm : 0 ≤ Real.log (m : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hm
  by_cases h1 : x.1 ≤ P
  · rw [if_pos h1, sub_self, zero_mul, abs_zero]
    exact hlogm
  · rw [if_neg h1, sub_zero, abs_mul]
    have hb1 : |M x.1| ≤ (1 : ℝ) := abs_M_le_one x.1
    have hb2 : |@ite ℝ (P < x.2 ∧ Nat.Prime x.2)
        (@instDecidableAnd (P < x.2) (Nat.Prime x.2) (Nat.decLt P x.2) (Classical.propDecidable _))
        (Λ x.2) 0| ≤ Real.log (m : ℝ) := by
      by_cases h2 : P < x.2 ∧ Nat.Prime x.2
      · rw [if_pos h2]
        have hΛ : Λ x.2 ≤ Real.log (x.2 : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        have hlogle : Real.log (x.2 : ℝ) ≤ Real.log (m : ℝ) := by
          apply Real.log_le_log
          · exact_mod_cast hx2pos
          · exact hx2le
        calc |Λ x.2| = Λ x.2 := abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)
          _ ≤ Real.log (x.2 : ℝ) := hΛ
          _ ≤ Real.log (m : ℝ) := hlogle
      · rw [if_neg h2, abs_zero]
        exact hlogm
    have hmb := mul_le_mul hb1 hb2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa using hmb

theorem abs_FPrime_le (P : ℕ) {m : ℕ} (hm : 0 < m) :
    |FPrime P m| ≤ ((m : ℝ) + 1) * Real.log (m : ℝ) := by
  have hlogm : 0 ≤ Real.log (m : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hm
  rw [FPrime_eq_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => Real.log (m : ℝ)) ?_) ?_
  · intro x hx
    exact abs_FTerm_le_log P hm hx
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hlogm
    have hc := card_divisorsAntidiagonal_le m
    exact_mod_cast hc

theorem norm_FPrime_le (P : ℕ) {m : ℕ} (hm : 0 < m) :
    ‖(FPrime P m : ℂ)‖ ≤ ((m : ℝ) + 1) * Real.log (m : ℝ) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_FPrime_le P hm

end B13
