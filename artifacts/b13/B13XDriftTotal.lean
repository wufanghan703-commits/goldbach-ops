import Mathlib
import Conjectures.Goldbach.B13XDriftCard

/-!
# b13: total cardinal bound for the `X` row drift

Combines `B13XDrift.Xf_sdiff_subset_filter` with the four class bounds of
`B13XDriftCard`: the rows of `Xf m` that are not rows of `Xf n` are at most

`(B1 m - B1 n) * (m / (U m + 1)) + (U n - U m) * (m / (U m + 1))
 + (B1 m - U m) * (Lcap n / (U m + 1)) + (B1 m - U m) * (m - n)`.
-/

open Finset

namespace B13XDrift

theorem Xf_sdiff_card_le {U B1 Lcap : ℕ → ℕ} (n m : ℕ) :
    (Xf U B1 Lcap m \ Xf U B1 Lcap n).card
      ≤ (B1 m - B1 n) * (m / (U m + 1)) + (U n - U m) * (m / (U m + 1))
        + (B1 m - U m) * (Lcap n / (U m + 1)) + (B1 m - U m) * (m - n) := by
  let A := (Xf U B1 Lcap m).filter (fun i => B1 n < i.1)
  let B := (Xf U B1 Lcap m).filter (fun i => i.1 ≤ U n)
  let C := (Xf U B1 Lcap m).filter (fun i => i.1 * i.2 ≤ Lcap n)
  let D := (Xf U B1 Lcap m).filter (fun i => n < i.1 * i.2)
  have hsub : Xf U B1 Lcap m \ Xf U B1 Lcap n ⊆ A ∪ B ∪ C ∪ D := by
    intro i hi
    have h := Xf_sdiff_subset_filter (U := U) (B1 := B1) (Lcap := Lcap) n m hi
    rw [Finset.mem_filter] at h
    obtain ⟨hm, hd⟩ := h
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    rcases hd with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm, h1⟩)))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hm, h2⟩))
    · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hm, h3⟩)))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm, h4⟩)
  have hA : A.card ≤ (B1 m - B1 n) * (m / (U m + 1)) := high_card_le (U := U) (B1 := B1) (Lcap := Lcap) n m
  have hB : B.card ≤ (U n - U m) * (m / (U m + 1)) := low_card_le (U := U) (B1 := B1) (Lcap := Lcap) n m
  have hC : C.card ≤ (B1 m - U m) * (Lcap n / (U m + 1)) := product_low_card_le (U := U) (B1 := B1) (Lcap := Lcap) n m
  have hD : D.card ≤ (B1 m - U m) * (m - n) := product_high_card_le (U := U) (B1 := B1) (Lcap := Lcap) n m
  calc (Xf U B1 Lcap m \ Xf U B1 Lcap n).card
      ≤ (A ∪ B ∪ C ∪ D).card := Finset.card_le_card hsub
    _ ≤ (A ∪ B ∪ C).card + D.card := Finset.card_union_le _ _
    _ ≤ ((A ∪ B).card + C.card) + D.card := by
        gcongr
        exact Finset.card_union_le _ _
    _ ≤ ((A.card + B.card) + C.card) + D.card := by
        gcongr
        exact Finset.card_union_le _ _
    _ ≤ (B1 m - B1 n) * (m / (U m + 1)) + (U n - U m) * (m / (U m + 1))
        + (B1 m - U m) * (Lcap n / (U m + 1)) + (B1 m - U m) * (m - n) := by
        linarith

/-- The same drift bound with `n` and `m` interchanged (rows that disappear). -/
theorem Xf_sdiff_card_le_swap {U B1 Lcap : ℕ → ℕ} (n m : ℕ) :
    (Xf U B1 Lcap n \ Xf U B1 Lcap m).card
      ≤ (B1 n - B1 m) * (n / (U n + 1)) + (U m - U n) * (n / (U n + 1))
        + (B1 n - U n) * (Lcap m / (U n + 1)) + (B1 n - U n) * (n - m) :=
  Xf_sdiff_card_le (U := U) (B1 := B1) (Lcap := Lcap) m n

/-- Symmetric-difference version: both the appearing and the disappearing rows
are controlled by the same formula. -/
theorem Xf_symm_card_le {U B1 Lcap : ℕ → ℕ} (n m : ℕ) :
    (Xf U B1 Lcap n \ Xf U B1 Lcap m).card + (Xf U B1 Lcap m \ Xf U B1 Lcap n).card
      ≤ ((B1 n - B1 m) * (n / (U n + 1)) + (U m - U n) * (n / (U n + 1))
          + (B1 n - U n) * (Lcap m / (U n + 1)) + (B1 n - U n) * (n - m))
        + ((B1 m - B1 n) * (m / (U m + 1)) + (U n - U m) * (m / (U m + 1))
          + (B1 m - U m) * (Lcap n / (U m + 1)) + (B1 m - U m) * (m - n)) :=
  add_le_add (Xf_sdiff_card_le_swap n m) (Xf_sdiff_card_le n m)

end B13XDrift
