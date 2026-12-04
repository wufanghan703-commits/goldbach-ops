import Mathlib

namespace B13D

/-- Splitting a filter on `q ∧ r` against a filter on `q`, when `q` implies `r`,
leaves the sum unchanged.  This is the abstract engine of the `longLow`
filter-drop step. -/
lemma sum_filter_and_eq {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β)
    (q r : α → Prop) [DecidablePred q] [DecidablePred r]
    [DecidablePred (fun x => q x ∧ r x)]
    (h : ∀ x ∈ s, q x → r x) :
    (∑ x ∈ s.filter (fun x => q x ∧ r x), f x) = ∑ x ∈ s.filter q, f x := by
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hq : q x
  · have hr : r x := h x hx hq
    simp [hq, hr]
  · simp [hq]

end B13D
