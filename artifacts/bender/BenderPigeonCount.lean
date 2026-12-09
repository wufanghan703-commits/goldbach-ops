import Mathlib
set_option maxRecDepth 20000
open scoped BigOperators
namespace BenderQ2P
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma chi_trichotomy (a : F) :
    quadraticChar F a = 1 ∨ quadraticChar F a = -1 ∨ quadraticChar F a = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact Or.inr (Or.inr quadraticChar_zero)
  · rcases quadraticChar_dichotomy ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

private lemma filter_zero_eq_singleton :
    (Finset.univ.filter (fun a : F => quadraticChar F a = 0)) = ({0} : Finset F) := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact quadraticChar_eq_zero_iff

private lemma sum_chi_eq (f : F → F) :
    (∑ x : F, quadraticChar F (f x))
      = ((Finset.univ.filter (fun x => quadraticChar F (f x) = 1)).card : ℤ)
        - ((Finset.univ.filter (fun x => quadraticChar F (f x) = -1)).card : ℤ) := by
  have hpt : ∀ x : F, quadraticChar F (f x)
      = (if quadraticChar F (f x) = 1 then (1 : ℤ) else 0)
        - (if quadraticChar F (f x) = -1 then (1 : ℤ) else 0) := by
    intro x
    rcases chi_trichotomy (f x) with h | h | h <;> simp [h]
  have h1 : (∑ x : F, quadraticChar F (f x))
      = ∑ x : F, ((if quadraticChar F (f x) = 1 then (1 : ℤ) else 0)
        - (if quadraticChar F (f x) = -1 then (1 : ℤ) else 0)) :=
    Finset.sum_congr rfl (fun x _ => hpt x)
  rw [h1, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_boole]
  · rw [Finset.sum_boole]

private lemma card_neg_one_two_mul (hF : ringChar F ≠ 2) :
    2 * (Finset.univ.filter (fun a : F => quadraticChar F a = -1)).card + 1 = Fintype.card F := by
  classical
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one' hF
  have hbF : quadraticChar F (b : F) = -1 := hb
  have hb0 : (b : F) ≠ 0 := Units.ne_zero b
  set S1 := Finset.univ.filter (fun a : F => quadraticChar F a = 1) with h1
  set S2 := Finset.univ.filter (fun a : F => quadraticChar F a = -1) with h2
  have hS1 : ∀ a ∈ S1, a * b ∈ S2 := by
    intro a ha
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_mul, ha, hbF]
    norm_num
  have hS2 : ∀ a ∈ S2, a * b ∈ S1 := by
    intro a ha
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_mul, ha, hbF]
    norm_num
  have hinj : ∀ x y : F, x * (b : F) = y * (b : F) → x = y :=
    fun x y h => mul_right_cancel₀ hb0 h
  have hle1 : S1.card ≤ S2.card := by
    have himg : S1.image (fun a => a * (b : F)) ⊆ S2 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
      exact hS1 a ha
    calc S1.card = (S1.image (fun a => a * (b : F))).card :=
          (Finset.card_image_of_injOn (s := S1) (f := fun a => a * (b : F)) (fun x _ y _ h => hinj x y h)).symm
      _ ≤ S2.card := Finset.card_le_card himg
  have hle2 : S2.card ≤ S1.card := by
    have himg : S2.image (fun a => a * (b : F)) ⊆ S1 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
      exact hS2 a ha
    calc S2.card = (S2.image (fun a => a * (b : F))).card :=
          (Finset.card_image_of_injOn (s := S2) (f := fun a => a * (b : F)) (fun x _ y _ h => hinj x y h)).symm
      _ ≤ S1.card := Finset.card_le_card himg
  have heq : S1.card = S2.card := le_antisymm hle1 hle2
  have hnot : (Finset.univ.filter (fun a : F => ¬ quadraticChar F a = 1)) = S2 ∪ ({0} : Finset F) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton, S2]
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
    rw [Finset.disjoint_singleton_right]
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [quadraticChar_zero]
    norm_num
  have hcard : Fintype.card F = S1.card + S2.card + 1 := by
    have hstep : Fintype.card F = S1.card + (Finset.univ.filter (fun a : F => ¬ quadraticChar F a = 1)).card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (p := fun a : F => quadraticChar F a = 1)
      show Fintype.card F = (Finset.univ.filter (fun a : F => quadraticChar F a = 1)).card + (Finset.univ.filter (fun a : F => ¬ quadraticChar F a = 1)).card
      rw [h, Finset.card_univ]
    rw [hstep, hnot, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    omega
  omega

private lemma sum_le_one_of_cover (f : F → F) (hF : ringChar F ≠ 2) {u : F}
    (hcover : ∀ t : F, quadraticChar F t = -1 → ∃ x : F, (u + 2 * x) ^ 2 - 4 * f x = t) :
    (∑ x : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x)) ≤ 1 := by
  set A : Finset F := Finset.univ.filter (fun x : F => quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x) = 1) with hA
  set B : Finset F := Finset.univ.filter (fun x : F => quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x) = -1) with hB
  set NS : Finset F := Finset.univ.filter (fun t : F => quadraticChar F t = -1) with hNS
  have hsum : (∑ x : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x))
      = (A.card : ℤ) - (B.card : ℤ) := by
    rw [hA, hB]
    exact sum_chi_eq _
  have hNSle : NS.card ≤ B.card := by
    let w' : F → F := fun t => if h : quadraticChar F t = -1 then Classical.choose (hcover t h) else 0
    have hw' : ∀ t (h : quadraticChar F t = -1), (u + 2 * w' t) ^ 2 - 4 * f (w' t) = t := by
      intro t h
      dsimp only [w']
      rw [dif_pos h]
      exact Classical.choose_spec (hcover t h)
    have hmaps : Set.MapsTo w' (↑NS : Set F) (↑B : Set F) := by
      intro t ht
      have ht' : quadraticChar F t = -1 := by
        rw [hNS] at ht
        simpa using ht
      show w' t ∈ B
      rw [hB]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hw' t ht']; exact ht'⟩
    have hinj : Set.InjOn w' (↑NS : Set F) := by
      intro t1 ht1 t2 ht2 h
      have h1 : quadraticChar F t1 = -1 := by
        rw [hNS] at ht1
        simpa using ht1
      have h2 : quadraticChar F t2 = -1 := by
        rw [hNS] at ht2
        simpa using ht2
      rw [← hw' t1 h1, ← hw' t2 h2, h]
    exact Finset.card_le_card_of_injOn w' hmaps hinj
  have hAB : A.card + B.card ≤ Fintype.card F := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [hA] at hx
      rw [hB] at hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
      omega
    have h := Finset.card_union_of_disjoint hdisj
    rw [← h]
    exact Finset.card_le_univ _
  have hcard : (2 : ℤ) * (NS.card : ℤ) + 1 = (Fintype.card F : ℤ) := by
    have h := card_neg_one_two_mul (F := F) hF
    have h2 : NS.card = (Finset.univ.filter (fun a : F => quadraticChar F a = -1)).card := by rw [hNS]
    rw [h2]
    exact_mod_cast h
  have hAB' : (A.card : ℤ) + (B.card : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hAB
  have hBN : (NS.card : ℤ) ≤ (B.card : ℤ) := by exact_mod_cast hNSle
  rw [hsum]
  linarith

/-- 鸽笼：`S_u > 1` 时存在非平方 `t ∉ W_u`。 -/
theorem exists_nonsquare_notMem_of_sum_gt_one (hF : ringChar F ≠ 2) (f : F → F) (u : F)
    (hS : (1 : ℤ) < ∑ x : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x)) :
    ∃ t : F, quadraticChar F t = -1 ∧ ∀ x : F, (u + 2 * x) ^ 2 - 4 * f x ≠ t := by
  by_contra h
  push_neg at h
  exact absurd (sum_le_one_of_cover f hF h) (by omega)

/-- 若 `g` 在 `F` 上求和等于 `2q`，则某个点的值 `> 1`。 -/
theorem exists_gt_one_of_sum (g : F → ℤ) (hsum : ∑ u : F, g u = 2 * (Fintype.card F : ℤ))
    (hq : 1 ≤ (Fintype.card F : ℤ)) : ∃ u : F, 1 < g u := by
  by_contra h
  push_neg at h
  have hle : (∑ u : F, g u) ≤ (Fintype.card F : ℤ) := by
    calc (∑ u : F, g u) ≤ ∑ _u : F, (1 : ℤ) := Finset.sum_le_sum (fun u _ => h u)
      _ = (Fintype.card F : ℤ) := by simp
  omega

/-- `f` 有三个根时，存在 `(u, t)`：`t` 非平方且不在 `W_u` 中。 -/
theorem exists_good_of_three_roots (hF : ringChar F ≠ 2) (f : F → F)
    (hsum : (∑ u : F, ∑ x : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x))
      = 2 * (Fintype.card F : ℤ))
    (hq : 1 ≤ (Fintype.card F : ℤ)) :
    ∃ u : F, ∃ t : F, quadraticChar F t = -1 ∧ ∀ x : F, (u + 2 * x) ^ 2 - 4 * f x ≠ t := by
  obtain ⟨u, hu⟩ := exists_gt_one_of_sum (fun u : F => ∑ x : F, quadraticChar F ((u + 2 * x) ^ 2 - 4 * f x)) hsum hq
  obtain ⟨t, ht, htx⟩ := exists_nonsquare_notMem_of_sum_gt_one hF f u hu
  exact ⟨u, t, ht, htx⟩
end BenderQ2P
