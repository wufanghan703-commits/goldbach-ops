
import Mathlib

open Finset

namespace BenderQ2Weil

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma chi_trichotomy (a : F) :
    quadraticChar F a = 1 ∨ quadraticChar F a = -1 ∨ quadraticChar F a = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inr (Or.inr quadraticChar_zero)
  · rcases quadraticChar_dichotomy ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

lemma filter_zero_eq_singleton :
    (univ.filter (fun a : F => quadraticChar F a = 0)) = ({0} : Finset F) := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact quadraticChar_eq_zero_iff

/-- In an odd finite field the number of nonsquares is `(q-1)/2`. -/
lemma card_neg_one_eq (hF : ringChar F ≠ 2) :
    (univ.filter (fun a : F => quadraticChar F a = -1)).card = (Fintype.card F - 1) / 2 := by
  classical
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one' hF
  have hbF : quadraticChar F (b : F) = -1 := hb
  have hb0 : (b : F) ≠ 0 := Units.ne_zero b
  set S1 := univ.filter (fun a : F => quadraticChar F a = 1) with h1
  set S2 := univ.filter (fun a : F => quadraticChar F a = -1) with h2
  have hS1 : ∀ a ∈ S1, a * b ∈ S2 := by
    intro a ha
    simp only [S1, mem_filter, mem_univ, true_and] at ha
    simp only [S2, mem_filter, mem_univ, true_and]
    rw [map_mul, ha, hbF]
    norm_num
  have hS2 : ∀ a ∈ S2, a * b ∈ S1 := by
    intro a ha
    simp only [S2, mem_filter, mem_univ, true_and] at ha
    simp only [S1, mem_filter, mem_univ, true_and]
    rw [map_mul, ha, hbF]
    norm_num
  have hinj : ∀ x y : F, x * (b : F) = y * (b : F) → x = y :=
    fun x y h => mul_right_cancel₀ hb0 h
  have hle1 : S1.card ≤ S2.card := by
    have himg : S1.image (fun a => a * (b : F)) ⊆ S2 := by
      intro c hc
      rcases mem_image.mp hc with ⟨a, ha, rfl⟩
      exact hS1 a ha
    calc S1.card = (S1.image (fun a => a * (b : F))).card :=
          (Finset.card_image_of_injOn (s := S1) (f := fun a => a * (b : F)) (fun x _ y _ h => hinj x y h)).symm
      _ ≤ S2.card := card_le_card himg
  have hle2 : S2.card ≤ S1.card := by
    have himg : S2.image (fun a => a * (b : F)) ⊆ S1 := by
      intro c hc
      rcases mem_image.mp hc with ⟨a, ha, rfl⟩
      exact hS2 a ha
    calc S2.card = (S2.image (fun a => a * (b : F))).card :=
          (Finset.card_image_of_injOn (s := S2) (f := fun a => a * (b : F)) (fun x _ y _ h => hinj x y h)).symm
      _ ≤ S1.card := card_le_card himg
  have heq : S1.card = S2.card := le_antisymm hle1 hle2
  have hnot : (univ.filter (fun a : F => ¬ quadraticChar F a = 1)) = S2 ∪ ({0} : Finset F) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, S2]
    constructor
    · intro h
      rcases chi_trichotomy a with h1 | h1 | h1
      · exact absurd h1 h
      · exact Or.inl h1
      · exact Or.inr (quadraticChar_eq_zero_iff.mp h1)
    · rintro (h | h)
      · rw [h]; norm_num
      · subst h; rw [quadraticChar_zero]; norm_num
  have hdisj : Disjoint S2 ({0} : Finset F) := by
    rw [disjoint_singleton_right]
    simp only [S2, mem_filter, mem_univ, true_and]
    rw [quadraticChar_zero]
    norm_num
  have hcard : Fintype.card F = S1.card + S2.card + 1 := by
    have hstep : Fintype.card F = S1.card + (univ.filter (fun a : F => ¬ quadraticChar F a = 1)).card := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset F)) (p := fun a : F => quadraticChar F a = 1)
      show Fintype.card F = (univ.filter (fun a : F => quadraticChar F a = 1)).card + (univ.filter (fun a : F => ¬ quadraticChar F a = 1)).card
      rw [h, card_univ]
    rw [hstep, hnot, card_union_of_disjoint hdisj, card_singleton]
    omega
  have h2 : S1.card + S2.card = Fintype.card F - 1 := by omega
  have hfin : S2.card = (Fintype.card F - 1) / 2 := by
    have h3 : Fintype.card F - 1 = 2 * S2.card := by omega
    rw [h3, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  exact hfin
/-! ### Lemma B: 若特征和 > 1，则存在不在 W 中的非平方元（记为 chi = -1）-/

theorem exists_neg_one_not_mem
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {W : Finset F}
    (hS : (1 : ℤ) < ∑ t ∈ W, quadraticChar F t) :
    ∃ t, t ∉ W ∧ quadraticChar F t = -1 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one' hF
  have hbF : quadraticChar F (b : F) = -1 := hb
  have hb0 : (b : F) ≠ 0 := Units.ne_zero b
  have hbij : (univ.filter (fun t : F => quadraticChar F t = 1)).card
      = (univ.filter (fun t : F => quadraticChar F t = -1)).card := by
    have hinj : ∀ x y : F, x * (b : F) = y * (b : F) → x = y :=
      fun x y h => mul_right_cancel₀ hb0 h
    have h1 : ∀ a : F, quadraticChar F a = 1 → quadraticChar F (a * (b : F)) = -1 := by
      intro a ha; rw [map_mul, ha, hbF]; norm_num
    have h2 : ∀ a : F, quadraticChar F a = -1 → quadraticChar F (a * (b : F)) = 1 := by
      intro a ha; rw [map_mul, ha, hbF]; norm_num
    have himg1 : (univ.filter (fun t : F => quadraticChar F t = 1)).image (fun a => a * (b : F))
        ⊆ (univ.filter (fun t : F => quadraticChar F t = -1)) := by
      intro c hc
      rcases mem_image.mp hc with ⟨a, ha, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h1 a ha
    have himg2 : (univ.filter (fun t : F => quadraticChar F t = -1)).image (fun a => a * (b : F))
        ⊆ (univ.filter (fun t : F => quadraticChar F t = 1)) := by
      intro c hc
      rcases mem_image.mp hc with ⟨a, ha, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h2 a ha
    have hle1 : (univ.filter (fun t : F => quadraticChar F t = 1)).card
        ≤ (univ.filter (fun t : F => quadraticChar F t = -1)).card := by
      calc (univ.filter (fun t : F => quadraticChar F t = 1)).card
          = ((univ.filter (fun t : F => quadraticChar F t = 1)).image (fun a => a * (b : F))).card :=
            (Finset.card_image_of_injOn (s := (univ.filter (fun t : F => quadraticChar F t = 1))) (f := fun a : F => a * (b : F)) (fun x _ y _ h => hinj x y h)).symm
          _ ≤ (univ.filter (fun t : F => quadraticChar F t = -1)).card := card_le_card himg1
    have hle2 : (univ.filter (fun t : F => quadraticChar F t = -1)).card
        ≤ (univ.filter (fun t : F => quadraticChar F t = 1)).card := by
      calc (univ.filter (fun t : F => quadraticChar F t = -1)).card
          = ((univ.filter (fun t : F => quadraticChar F t = -1)).image (fun a => a * (b : F))).card :=
            (Finset.card_image_of_injOn (s := (univ.filter (fun t : F => quadraticChar F t = -1))) (f := fun a : F => a * (b : F)) (fun x _ y _ h => hinj x y h)).symm
          _ ≤ (univ.filter (fun t : F => quadraticChar F t = 1)).card := card_le_card himg2
    exact le_antisymm hle1 hle2
  have hBeq : (W.filter (fun t : F => quadraticChar F t = -1))
      = (univ.filter (fun t : F => quadraticChar F t = -1)) := by
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra hw
      exact hcon t hw h
  have hpt : ∀ t ∈ W, quadraticChar F t
      = (if quadraticChar F t = 1 then (1 : ℤ) else 0) - (if quadraticChar F t = -1 then (1 : ℤ) else 0) := by
    intro t _
    rcases chi_trichotomy t with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  have hsum1 : ∑ t ∈ W, quadraticChar F t
      = (∑ t ∈ W, (if quadraticChar F t = 1 then (1 : ℤ) else 0))
        - (∑ t ∈ W, (if quadraticChar F t = -1 then (1 : ℤ) else 0)) := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
  have hA : (∑ t ∈ W, (if quadraticChar F t = 1 then (1 : ℤ) else 0))
      = ((W.filter (fun t : F => quadraticChar F t = 1)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  have hB : (∑ t ∈ W, (if quadraticChar F t = -1 then (1 : ℤ) else 0))
      = ((W.filter (fun t : F => quadraticChar F t = -1)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  have hAle : (W.filter (fun t : F => quadraticChar F t = 1)).card
      ≤ (univ.filter (fun t : F => quadraticChar F t = 1)).card :=
    Finset.card_le_card (Finset.filter_subset_filter (p := fun t : F => quadraticChar F t = 1) (Finset.subset_univ W))
  have hCe : (univ.filter (fun t : F => quadraticChar F t = 1)).card
      = (univ.filter (fun t : F => quadraticChar F t = -1)).card := hbij
  have hbound : ∑ t ∈ W, quadraticChar F t ≤ 0 := by
    rw [hsum1, hA, hB, hBeq]
    have h1 : ((W.filter (fun t : F => quadraticChar F t = 1)).card : ℤ)
        ≤ ((univ.filter (fun t : F => quadraticChar F t = 1)).card : ℤ) := by exact_mod_cast hAle
    have h2 : ((univ.filter (fun t : F => quadraticChar F t = 1)).card : ℤ)
        = ((univ.filter (fun t : F => quadraticChar F t = -1)).card : ℤ) := by exact_mod_cast hCe
    linarith
  linarith [hS, hbound]

end BenderQ2Weil
