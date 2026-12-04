import Conjectures.Goldbach.B13DriftSplit

namespace B13D

/-- Norm bound for the difference of two sums: only the rows exclusive to one
of the two finsets contribute.  This is the quantitative form used for the
`farCount (n+2j) − farCount n` drift. -/
lemma norm_sum_sub_sum_le {α β : Type*} [DecidableEq α] [NormedAddCommGroup β]
    (s t : Finset α) (f : α → β) :
    ‖(∑ x ∈ s, f x) - (∑ x ∈ t, f x)‖
      ≤ (∑ x ∈ s \ t, ‖f x‖) + ∑ x ∈ t \ s, ‖f x‖ := by
  classical
  rw [sum_sub_sum_eq_sdiff]
  calc ‖(∑ x ∈ s \ t, f x) - (∑ x ∈ t \ s, f x)‖
      ≤ ‖∑ x ∈ s \ t, f x‖ + ‖∑ x ∈ t \ s, f x‖ := norm_sub_le _ _
    _ ≤ (∑ x ∈ s \ t, ‖f x‖) + ∑ x ∈ t \ s, ‖f x‖ :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)

end B13D
