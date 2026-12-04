import Mathlib

/-!
# 把两个有限和的差拆成公共行 / 只出现在左 / 只出现在右三部分
-/

section AddCommGroup

variable {α β : Type*} [DecidableEq α] [AddCommGroup β]

theorem sum_sub_sum_eq (s t : Finset α) (f g : α → β) :
    (∑ i ∈ s, f i) - (∑ i ∈ t, g i) =
      (∑ i ∈ s ∩ t, (f i - g i)) + (∑ i ∈ s \ t, f i) - (∑ i ∈ t \ s, g i) := by
  have h1 : (∑ i ∈ s, f i) = (∑ i ∈ s ∩ t, f i) + (∑ i ∈ s \ t, f i) := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hx hx'
      exact hx'.2 hx.2
  have h2 : (∑ i ∈ t, g i) = (∑ i ∈ s ∩ t, g i) + (∑ i ∈ t \ s, g i) := by
    rw [← Finset.sum_union]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_inter, Finset.mem_sdiff] at hx hx'
      exact hx'.2 hx.1
  rw [h1, h2, Finset.sum_sub_distrib]
  abel

end AddCommGroup

section Normed

variable {α β : Type*} [DecidableEq α] [NormedAddCommGroup β]

theorem norm_sum_sub_sum_le (s t : Finset α) (f g : α → β) :
    ‖(∑ i ∈ s, f i) - (∑ i ∈ t, g i)‖ ≤
      (∑ i ∈ s ∩ t, ‖f i - g i‖) + (∑ i ∈ s \ t, ‖f i‖) + (∑ i ∈ t \ s, ‖g i‖) := by
  rw [sum_sub_sum_eq]
  calc ‖(∑ i ∈ s ∩ t, (f i - g i)) + (∑ i ∈ s \ t, f i) - (∑ i ∈ t \ s, g i)‖
      ≤ ‖(∑ i ∈ s ∩ t, (f i - g i)) + (∑ i ∈ s \ t, f i)‖ + ‖∑ i ∈ t \ s, g i‖ :=
        norm_sub_le _ _
    _ ≤ (‖∑ i ∈ s ∩ t, (f i - g i)‖ + ‖∑ i ∈ s \ t, f i‖) + ‖∑ i ∈ t \ s, g i‖ := by
        have := norm_add_le (∑ i ∈ s ∩ t, (f i - g i)) (∑ i ∈ s \ t, f i)
        gcongr
    _ ≤ (∑ i ∈ s ∩ t, ‖f i - g i‖) + (∑ i ∈ s \ t, ‖f i‖) + (∑ i ∈ t \ s, ‖g i‖) := by
        gcongr
        · exact norm_sum_le _ _
        · exact norm_sum_le _ _
        · exact norm_sum_le _ _

end Normed