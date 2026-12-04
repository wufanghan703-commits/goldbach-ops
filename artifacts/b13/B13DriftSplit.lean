import Conjectures.Goldbach.B13XMap

namespace B13D

/-- Difference of two sums over different finsets splits into the rows each one
has and the other lacks.  This is the row-level form of the drift decomposition
`farCount (n+2j) - farCount n`. -/
lemma sum_sub_sum_eq_sdiff {α β : Type*} [DecidableEq α] [AddCommGroup β] (s t : Finset α) (f : α → β) :
    (∑ x ∈ s, f x) - (∑ x ∈ t, f x)
      = (∑ x ∈ s \ t, f x) - (∑ x ∈ t \ s, f x) := by
  classical
  have h1 : (∑ x ∈ s \ (s ∩ t), f x) + (∑ x ∈ s ∩ t, f x) = ∑ x ∈ s, f x :=
    Finset.sum_sdiff (Finset.inter_subset_left)
  have h1' : s \ (s ∩ t) = s \ t := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [h1'] at h1
  have h2 : (∑ x ∈ t \ (t \ s), f x) + (∑ x ∈ t \ s, f x) = ∑ x ∈ t, f x :=
    Finset.sum_sdiff (Finset.sdiff_subset)
  have h2' : t \ (t \ s) = s ∩ t := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [h2'] at h2
  rw [← h1, ← h2]
  abel

end B13D
