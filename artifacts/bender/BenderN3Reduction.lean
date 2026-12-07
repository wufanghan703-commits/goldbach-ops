import Mathlib

open Polynomial

namespace BenderN3

variable {q : Nat} [Fact q.Prime]

theorem decompose_add (a b c B Cc : ZMod q) :
    (X^3 + C (a - 1) * X^2 + C B * X + C Cc) +
      (X^2 + C (b - B) * X + C (c - Cc)) = X^3 + C a * X^2 + C b * X + C c := by
  simp only [C_sub, C_1]
  ring

theorem decompose_monic (b B c Cc : ZMod q) :
    (X^2 + C (b - B) * X + C (c - Cc) : (ZMod q)[X]).Monic := by
  monicity!

theorem decompose_natDegree (b B c Cc : ZMod q) :
    (X^2 + C (b - B) * X + C (c - Cc) : (ZMod q)[X]).natDegree = 2 := by
  compute_degree!

theorem cubic_monic (a B Cc : ZMod q) :
    (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).Monic := by
  monicity!

theorem cubic_natDegree (a B Cc : ZMod q) :
    (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).natDegree = 3 := by
  compute_degree!

theorem cubic_irreducible_of_no_root (a B Cc : ZMod q)
    (h : ∀ x, (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).eval x ≠ 0) :
    Irreducible (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_natDegree]; simp
  · intro x hx
    exact h x hx

theorem quadratic_irreducible_of_discrim_nonsquare (hq2 : q ≠ 2) (bB cc : ZMod q)
    (hns : ¬ IsSquare (bB ^ 2 - 4 * cc)) :
    Irreducible (X^2 + C bB * X + C cc : (ZMod q)[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h2 : (X^2 + C bB * X + C cc : (ZMod q)[X]).natDegree = 2 := by compute_degree!
    rw [h2]; simp
  · intro x hx
    have hx' : x ^ 2 + bB * x + cc = 0 := by
      simpa using hx
    refine hns ⟨2 * x + bB, ?_⟩
    calc
      bB ^ 2 - 4 * cc = (2 * x + bB) * (2 * x + bB) - 4 * (x ^ 2 + bB * x + cc) := by ring
      _ = (2 * x + bB) * (2 * x + bB) := by rw [hx']; ring

theorem bender_three_of_exists (a b c : ZMod q) (hq2 : q ≠ 2)
    (hex : ∃ B Cc, (∀ x, (X^3 + C (a - 1) * X^2 + C B * X + C Cc : (ZMod q)[X]).eval x ≠ 0)
      ∧ ¬ IsSquare ((b - B) ^ 2 - 4 * (c - Cc))) :
    ∃ g h : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  rcases hex with ⟨B, Cc, hg, hns⟩
  exact ⟨_, _, cubic_monic a B Cc, cubic_irreducible_of_no_root a B Cc hg, cubic_natDegree a B Cc,
    decompose_monic b B c Cc, quadratic_irreducible_of_discrim_nonsquare hq2 (b - B) (c - Cc) hns,
    decompose_natDegree b B c Cc, (decompose_add a b c B Cc).symm⟩

theorem shift_eval (α β x : ZMod q) :
    (((X - C α) ^ 3 + C β : (ZMod q)[X]).eval x) = (x - α) ^ 3 + β := by
  simp

theorem eval_standard (a α β x : ZMod q) (hα : 3 * α = 1 - a) :
    (X^3 + C (a - 1) * X^2 + C (3 * α ^ 2) * X + C (β - α ^ 3) : (ZMod q)[X]).eval x
      = (x - α) ^ 3 + β := by
  have h1 : a - 1 + 3 * α = 0 := by linear_combination hα
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination (x ^ 2) * h1

theorem bender_three_of_shift (hq2 : q ≠ 2) (a b c α β : ZMod q)
    (hα : 3 * α = 1 - a)
    (hnc : ¬ ∃ y : ZMod q, y ^ 3 = -β)
    (hns : ¬ IsSquare ((b - 3 * α ^ 2) ^ 2 - 4 * (c + α ^ 3 - β))) :
    ∃ g h : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  refine bender_three_of_exists a b c hq2 ⟨3 * α ^ 2, β - α ^ 3, ?_, ?_⟩
  · intro x hcon
    rw [eval_standard a α β x hα] at hcon
    apply hnc
    exact ⟨x - α, by linear_combination hcon⟩
  · have hEq : (b - 3 * α ^ 2) ^ 2 - 4 * (c - (β - α ^ 3)) =
        (b - 3 * α ^ 2) ^ 2 - 4 * (c + α ^ 3 - β) := by ring
    rw [hEq]; exact hns

end BenderN3