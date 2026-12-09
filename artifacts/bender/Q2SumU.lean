
import Mathlib

/-! # Lemma A: ∑ w, χ(w² − D) = −1 （D ≠ 0，奇特征） -/

namespace BenderQ2Weil

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem two_ne_zero_of_ringChar_ne_two (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hp : (ringChar F).Prime := CharP.char_is_prime F _
  have hdvd : ringChar F ∣ 2 := by
    rw [← CharP.cast_eq_zero_iff F (ringChar F) 2]
    exact h2
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hdvd with h | h
  · exact absurd h hp.ne_one
  · exact hF h

private theorem fac_eq (hF : ringChar F ≠ 2) {D : F} {x y : F} (hp : y ^ 2 = x ^ 2 - D) :
    D = (x - y) * (x + y) := by
  have h' : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  rw [h', hp]
  ring

/-- (w, y) ↦ w − y。 -/
private noncomputable def pairToUnit (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0)
    (p : {p : F × F // p.2 ^ 2 = p.1 ^ 2 - D}) : {u : F // u ≠ 0} :=
  ⟨p.1.1 - p.1.2, by
    have hfac := fac_eq hF p.2
    intro h
    have hD0 : D = 0 := by rw [hfac, h, zero_mul]
    exact hD hD0⟩

/-- u ↦ ((u + D/u)/2, (D/u − u)/2)。 -/
private noncomputable def unitToPair (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0)
    (u : {u : F // u ≠ 0}) : {p : F × F // p.2 ^ 2 = p.1 ^ 2 - D} :=
  ⟨((u.1 + D * u.1⁻¹) / 2, (D * u.1⁻¹ - u.1) / 2), by
    have hu : u.1 ≠ 0 := u.2
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
    field_simp [hu, h2]
    ring_nf⟩

private theorem pair_left_inv (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0)
    (p : {p : F × F // p.2 ^ 2 = p.1 ^ 2 - D}) :
    unitToPair hF hD (pairToUnit hF hD p) = p := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  have hfac := fac_eq hF hp
  have hne : x - y ≠ 0 := by
    intro h
    have hD0 : D = 0 := by rw [hfac, h, zero_mul]
    exact hD hD0
  have h1 : D * (x - y)⁻¹ = x + y := by
    rw [hfac]
    field_simp [hne]
  apply Subtype.ext
  simp only [unitToPair, pairToUnit]
  apply Prod.ext
  · show (x - y + D * (x - y)⁻¹) / 2 = x
    rw [h1]
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
    field_simp [h2]
    ring
  · show (D * (x - y)⁻¹ - (x - y)) / 2 = y
    rw [h1]
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
    field_simp [h2]
    ring

private theorem pair_right_inv (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0)
    (u : {u : F // u ≠ 0}) :
    pairToUnit hF hD (unitToPair hF hD u) = u := by
  obtain ⟨u, hu⟩ := u
  apply Subtype.ext
  show ((u + D * u⁻¹) / 2) - ((D * u⁻¹ - u) / 2) = u
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  field_simp [hu, h2]
  ring

/-- 数对 (w, y) 满足 y² = w² − D 的个数 = q − 1。 -/
theorem card_pairs (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0) :
    Nat.card {p : F × F // p.2 ^ 2 = p.1 ^ 2 - D} = Fintype.card F - 1 := by
  let e : {p : F × F // p.2 ^ 2 = p.1 ^ 2 - D} ≃ {u : F // u ≠ 0} :=
    { toFun := pairToUnit hF hD
      invFun := unitToPair hF hD
      left_inv := pair_left_inv hF hD
      right_inv := pair_right_inv hF hD }
  have h1 : Nat.card {p : F × F // p.2 ^ 2 = p.1 ^ 2 - D} = Nat.card {u : F // u ≠ 0} :=
    Nat.card_congr e
  have h2 : Nat.card {u : F // u ≠ 0} = Fintype.card F - 1 := by
    have hcard : (Finset.univ.filter (fun u : F => u ≠ 0)).card = Fintype.card F - 1 := by
      have hfin : (Finset.univ.filter (fun u : F => u ≠ 0)) = Finset.univ.erase 0 := by
        ext u; simp
      rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hsub : Nat.card {u : F // u ≠ 0} = (Finset.univ.filter (fun u : F => u ≠ 0)).card := by
      rw [← Fintype.card_subtype]
      exact Nat.card_eq_fintype_card
    rw [hsub, hcard]
  rw [h1, h2]

/-- Lemma A。 -/
theorem sum_chi_sq_sub (hF : ringChar F ≠ 2) {D : F} (hD : D ≠ 0) :
    ∑ w : F, quadraticChar F (w ^ 2 - D) = -1 := by
  have hcard : ∀ w : F, (quadraticChar F (w ^ 2 - D) : ℤ)
      = (Nat.card {y : F // y ^ 2 = w ^ 2 - D} : ℤ) - 1 := by
    intro w
    have hs := quadraticChar_card_sqrts (F := F) hF (w ^ 2 - D)
    have hnat : Nat.card {y : F // y ^ 2 = w ^ 2 - D}
        = (Finset.univ.filter (fun y : F => y ^ 2 = w ^ 2 - D)).card := by
      rw [← Fintype.card_subtype]
      exact Nat.card_eq_fintype_card
    have h1 : Nat.card {y : F // y ^ 2 = w ^ 2 - D}
        = (Finset.univ.filter (fun y : F => y ^ 2 = w ^ 2 - D)).card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype _
    have h2 : ({y : F | y ^ 2 = w ^ 2 - D}.toFinset : Finset F)
        = (Finset.univ.filter (fun y : F => y ^ 2 = w ^ 2 - D)) := by
      ext y; simp
    rw [h1]
    have h3 : ((Finset.univ.filter (fun y : F => y ^ 2 = w ^ 2 - D)).card : ℤ)
        = ({y : F | y ^ 2 = w ^ 2 - D}.toFinset.card : ℤ) := by rw [← h2]
    rw [h3, hs]
    ring
  have hsig : (∑ w : F, (Nat.card {y : F // y ^ 2 = w ^ 2 - D} : ℤ))
      = (Nat.card {p : F × F // p.2 ^ 2 = p.1 ^ 2 - D} : ℤ) := by
    have hs2 : (∑ w : F, (Nat.card {y : F // y ^ 2 = w ^ 2 - D} : ℤ))
        = (Nat.card (Σ w : F, {y : F // y ^ 2 = w ^ 2 - D}) : ℤ) := by
      rw [Nat.card_sigma]
      push_cast
      rfl
    rw [hs2]
    congr 1
    exact Nat.card_congr
      { toFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
        invFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        left_inv := fun q => by rcases q with ⟨w, ⟨y, hy⟩⟩; rfl
        right_inv := fun p => by rcases p with ⟨⟨w, y⟩, hp⟩; rfl }
  have hsum : (∑ w : F, (quadraticChar F (w ^ 2 - D) : ℤ))
      = (∑ w : F, ((Nat.card {y : F // y ^ 2 = w ^ 2 - D} : ℤ) - 1)) := by
    exact Finset.sum_congr rfl (fun w _ => hcard w)
  rw [hsum, Finset.sum_sub_distrib, hsig, card_pairs hF hD]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Nat.cast_sub hq]
  simp [Finset.sum_const, Finset.card_univ]



private theorem sum_chi_sq (hF : ringChar F ≠ 2) :
    (∑ w : F, quadraticChar F (w ^ 2)) = (Fintype.card F : ℤ) - 1 := by
  have hconst : ∀ w ∈ Finset.univ.erase (0 : F), quadraticChar F (w ^ 2) = (1 : ℤ) := by
    intro w hw
    rw [Finset.mem_erase] at hw
    simp [quadraticChar_sq_one' hw.1]
  have h1 : (∑ w ∈ Finset.univ.erase (0 : F), quadraticChar F (w ^ 2))
      = ((Finset.univ.erase (0 : F)).card : ℤ) := by
    rw [Finset.sum_congr rfl hconst]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : F)).card : ℤ) = (Fintype.card F : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hq]
    simp
  rw [← Finset.sum_erase_add Finset.univ (fun w => quadraticChar F (w ^ 2)) (Finset.mem_univ (0 : F))]
  rw [h1, hcard]
  simp

/-- ∑_u S_u = q(r−1)。 -/
theorem sum_u_Su (hF : ringChar F ≠ 2) (f : F → F) :
    (∑ u : F, (∑ x : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x)))
      = (Fintype.card F : ℤ) *
          (((Finset.univ.filter (fun x => f x = 0)).card : ℤ) - 1) := by
  rw [Finset.sum_comm]
  have h4 : (4 : F) ≠ 0 := by
    have h2 := two_ne_zero_of_ringChar_ne_two hF
    have h22 : (4 : F) = 2 * 2 := by norm_num
    rw [h22]
    exact mul_ne_zero h2 h2
  have hx : ∀ x : F, (∑ u : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x))
      = (if f x = 0 then (Fintype.card F : ℤ) - 1 else -1) := by
    intro x
    have hshift : (∑ u : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x))
        = ∑ w : F, quadraticChar F (w ^ 2 - 4 * f x) :=
      Fintype.sum_equiv (Equiv.addRight (2 * x))
        (fun u => quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x))
        (fun w => quadraticChar F (w ^ 2 - 4 * f x)) (fun u => rfl)
    rw [hshift]
    by_cases h : f x = 0
    · have hzero : (∑ w : F, quadraticChar F (w ^ 2 - 4 * f x)) = ∑ w : F, quadraticChar F (w ^ 2) := by
        apply Finset.sum_congr rfl
        intro w _
        rw [h, mul_zero, sub_zero]
      rw [if_pos h, hzero]
      exact sum_chi_sq hF
    · rw [if_neg h]
      exact sum_chi_sq_sub hF (mul_ne_zero h4 h)
  rw [Finset.sum_congr rfl (fun x _ => hx x)]
  have hpoint : ∀ x : F, (if f x = 0 then (Fintype.card F : ℤ) - 1 else -1)
      = (-1 : ℤ) + (if f x = 0 then (Fintype.card F : ℤ) else 0) := by
    intro x; by_cases h : f x = 0 <;> simp [h] <;> ring
  rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_add_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

end BenderQ2Weil
