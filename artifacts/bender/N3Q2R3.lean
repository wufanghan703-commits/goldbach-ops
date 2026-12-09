import Mathlib
import Conjectures.Goldbach.Q2P
import Conjectures.Goldbach.Q2SumU
open Polynomial
namespace BenderN3R3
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

theorem bender_three_of_direct (hq2 : q ≠ 2) (a b c u t : ZMod q)
    (hns : ¬ IsSquare t)
    (hgood : ∀ x : ZMod q,
      (u + 2 * x) ^ 2 - 4 * ((X^3 + C a * X^2 + C b * X + C c : (ZMod q)[X]).eval x) ≠ t) :
    ∃ g h : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  have h4 : (4 : ZMod q) ≠ 0 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by
      have : (2 : ZMod q) * 2 = 0 := by
        rw [← show (4 : ZMod q) = 2 * 2 by norm_num, h]
      rcases mul_eq_zero.mp this with hh | hh
      · exact hh
      · exact hh
    exact hq2 (by
      have hdvd : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h2
      have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hq2le : 2 ≤ q := (Fact.out : q.Prime).two_le
      omega)
  refine bender_three_of_exists a b c hq2 ⟨b - u, c - (u ^ 2 - t) * (4 : ZMod q)⁻¹, ?_, ?_⟩
  · intro x hx
    have hid : (u + 2 * x) ^ 2 - 4 * ((X^3 + C a * X^2 + C b * X + C c : (ZMod q)[X]).eval x)
        = t - 4 * ((X^3 + C (a - 1) * X^2 + C (b - u) * X + C (c - (u ^ 2 - t) * (4 : ZMod q)⁻¹) : (ZMod q)[X]).eval x) := by
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg, eval_one, C_sub, C_1]
      field_simp
      ring
    exact hgood x (by rw [hid, hx]; ring)
  · have hEq : (b - (b - u)) ^ 2 - 4 * (c - (c - (u ^ 2 - t) * (4 : ZMod q)⁻¹)) = t := by
      field_simp
      ring
    rw [hEq]
    exact hns

theorem bender_three_q2_r3 (hq2 : q ≠ 2) (a b c : ZMod q)
    (hsum : (∑ u : ZMod q, ∑ x : ZMod q,
        quadraticChar (ZMod q) ((u + 2 * x) ^ 2 - 4 * ((X^3 + C a * X^2 + C b * X + C c : (ZMod q)[X]).eval x)))
      = 2 * (Fintype.card (ZMod q) : ℤ))
    (hcard : 1 ≤ (Fintype.card (ZMod q) : ℤ)) :
    ∃ g h : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  have hF : ringChar (ZMod q) ≠ 2 := by
    have hrc : ringChar (ZMod q) = q := ZMod.ringChar_zmod_n q
    rw [hrc]; exact hq2
  obtain ⟨u, t, ht, hgood⟩ := BenderQ2P.exists_good_of_three_roots (F := ZMod q) hF
    (fun x => (X^3 + C a * X^2 + C b * X + C c : (ZMod q)[X]).eval x) hsum hcard
  have hns : ¬ IsSquare t := (quadraticChar_neg_one_iff_not_isSquare).mp ht
  exact bender_three_of_direct hq2 a b c u t hns hgood

theorem bender_three_q2_r3_uncond (hq2 : q ≠ 2) (a b c : ZMod q)
    (hroots : ((Finset.univ.filter (fun x : ZMod q => (X^3 + C a * X^2 + C b * X + C c : (ZMod q)[X]).eval x = 0)).card : ℤ) = 3)
    (hcard : 1 ≤ (Fintype.card (ZMod q) : ℤ)) :
    ∃ g h : (ZMod q)[X], g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h := by
  have hF : ringChar (ZMod q) ≠ 2 := by
    have hrc : ringChar (ZMod q) = q := ZMod.ringChar_zmod_n q
    rw [hrc]; exact hq2
  have hsum : (∑ u : ZMod q, ∑ x : ZMod q,
      quadraticChar (ZMod q) ((u + 2 * x) ^ 2 - 4 * ((X^3 + C a * X^2 + C b * X + C c : (ZMod q)[X]).eval x)))
      = 2 * (Fintype.card (ZMod q) : ℤ) := by
    rw [BenderQ2Weil.sum_u_Su hF (fun x : ZMod q => ((X^3 + C a * X^2 + C b * X + C c : (ZMod q)[X]).eval x)), hroots]
    ring
  exact bender_three_q2_r3 hq2 a b c hsum hcard

end BenderN3R3
