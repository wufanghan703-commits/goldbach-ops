import Mathlib

namespace B13Direct

open Finset

/-- 公共行 + 离开行：指标集从 t 缩到 s 时，两和之差由 s 上的逐项差与离开行的总质量控制。 -/
theorem abs_sum_sub_le_of_subset {a : Type*} [DecidableEq a]
    (s t : Finset a) (f g : a -> Complex) (h : s ⊆ t) :
    ‖∑ i ∈ s, f i - ∑ i ∈ t, g i‖ ≤
      ∑ i ∈ s, ‖f i - g i‖ + ∑ i ∈ t \ s, ‖g i‖ := by
  have hsplit : ∑ i ∈ t, g i = ∑ i ∈ s, g i + ∑ i ∈ t \ s, g i := by
    rw [← Finset.sum_sdiff h]
    ring
  have hsub : ∑ i ∈ s, f i - (∑ i ∈ s, g i + ∑ i ∈ t \ s, g i)
      = ∑ i ∈ s, (f i - g i) - ∑ i ∈ t \ s, g i := by
    rw [Finset.sum_sub_distrib]
    ring
  calc ‖∑ i ∈ s, f i - ∑ i ∈ t, g i‖
      = ‖∑ i ∈ s, (f i - g i) - ∑ i ∈ t \ s, g i‖ := by rw [hsplit, hsub]
    _ ≤ ‖∑ i ∈ s, (f i - g i)‖ + ‖∑ i ∈ t \ s, g i‖ := norm_sub_le _ _
    _ ≤ ∑ i ∈ s, ‖f i - g i‖ + ∑ i ∈ t \ s, ‖g i‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)

/-- 双边版本：公共行 + 两侧各自进入的行。 -/
theorem abs_sum_sub_sum_le {a : Type*} [DecidableEq a]
    (s t : Finset a) (f g : a -> Complex) :
    ‖∑ i ∈ s, f i - ∑ i ∈ t, g i‖ ≤
      ∑ i ∈ s ∩ t, ‖f i - g i‖ + ∑ i ∈ s \ t, ‖f i‖ + ∑ i ∈ t \ s, ‖g i‖ := by
  have hs : ∑ i ∈ s, f i = ∑ i ∈ s ∩ t, f i + ∑ i ∈ s \ t, f i := by
    have h := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := s) (f := f) (Finset.inter_subset_left)
    have he : s \ (s ∩ t) = s \ t := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [he] at h
    rw [← h]
    ring
  have ht : ∑ i ∈ t, g i = ∑ i ∈ s ∩ t, g i + ∑ i ∈ t \ s, g i := by
    have h := Finset.sum_sdiff (s₁ := s ∩ t) (s₂ := t) (f := g) (Finset.inter_subset_right)
    have he : t \ (s ∩ t) = t \ s := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [he] at h
    rw [← h]
    ring
  have hmid : (∑ i ∈ s ∩ t, f i + ∑ i ∈ s \ t, f i) -
        (∑ i ∈ s ∩ t, g i + ∑ i ∈ t \ s, g i)
      = (∑ i ∈ s ∩ t, (f i - g i)) + (∑ i ∈ s \ t, f i - ∑ i ∈ t \ s, g i) := by
    rw [Finset.sum_sub_distrib]
    ring
  have h1 := norm_add_le (∑ i ∈ s ∩ t, (f i - g i))
    (∑ i ∈ s \ t, f i - ∑ i ∈ t \ s, g i)
  have h2 := norm_sub_le (∑ i ∈ s \ t, f i) (∑ i ∈ t \ s, g i)
  have h3 := norm_sum_le (s ∩ t) (fun i => f i - g i)
  have h4 := norm_sum_le (s \ t) f
  have h5 := norm_sum_le (t \ s) g
  calc ‖∑ i ∈ s, f i - ∑ i ∈ t, g i‖
      = ‖(∑ i ∈ s ∩ t, (f i - g i)) + (∑ i ∈ s \ t, f i - ∑ i ∈ t \ s, g i)‖ := by
          rw [hs, ht, hmid]
    _ ≤ ‖∑ i ∈ s ∩ t, (f i - g i)‖ + ‖∑ i ∈ s \ t, f i - ∑ i ∈ t \ s, g i‖ := h1
    _ ≤ ‖∑ i ∈ s ∩ t, (f i - g i)‖ + (‖∑ i ∈ s \ t, f i‖ + ‖∑ i ∈ t \ s, g i‖) := by
          linarith
    _ ≤ (∑ i ∈ s ∩ t, ‖f i - g i‖) + (∑ i ∈ s \ t, ‖f i‖ + ∑ i ∈ t \ s, ‖g i‖) := by
          linarith
    _ = ∑ i ∈ s ∩ t, ‖f i - g i‖ + ∑ i ∈ s \ t, ‖f i‖ + ∑ i ∈ t \ s, ‖g i‖ := by ring

end B13Direct
namespace B13Direct

theorem abs_sum_mul_sub_le_of_count_diff {a : Type*} [DecidableEq a]
    (s : Finset a) (w c1 c2 : a -> Complex) (h : ∀ i ∈ s, ‖c2 i - c1 i‖ ≤ 1) :
    ‖∑ i ∈ s, w i * c2 i - ∑ i ∈ s, w i * c1 i‖ ≤ ∑ i ∈ s, ‖w i‖ := by
  have hs : ∑ i ∈ s, w i * c2 i - ∑ i ∈ s, w i * c1 i
      = ∑ i ∈ s, w i * (c2 i - c1 i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hs]
  calc ‖∑ i ∈ s, w i * (c2 i - c1 i)‖
      ≤ ∑ i ∈ s, ‖w i * (c2 i - c1 i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖w i‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        calc ‖w i‖ * ‖c2 i - c1 i‖ ≤ ‖w i‖ * 1 :=
              mul_le_mul_of_nonneg_left (h i hi) (norm_nonneg _)
          _ = ‖w i‖ := mul_one _

end B13Direct