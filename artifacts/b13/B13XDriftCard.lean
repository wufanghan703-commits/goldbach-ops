import Mathlib
import Conjectures.Goldbach.B13XDrift

/-!
# b13: cardinal bounds for two of the four `X` drift classes

`B13XDrift.Xf_sdiff_subset_filter` shows that a row new in `Xf m` (relative to
`Xf n`) crosses one of `U n`, `Lcap n`, `B1 n`, `n`.  This file bounds the two
"single-coordinate" classes:

* rows with `B1 n < a` — at most `(B1 m - B1 n) * (m / (U m + 1))`;
* rows with `a ≤ U n` — at most `(U n - U m) * (m / (U m + 1))`.

Both use the fact that every row of `Xf m` has `a > U m` and `a*b ≤ m`, hence
`b ≤ m / (U m + 1)`.
-/

open Finset

namespace B13XDrift

/-- Rows of `Xf m` whose first coordinate exceeds `B1 n`. -/
theorem high_card_le {U B1 Lcap : ℕ → ℕ} (n m : ℕ) :
    ((Xf U B1 Lcap m).filter (fun i => B1 n < i.1)).card
      ≤ (B1 m - B1 n) * (m / (U m + 1)) := by
  have hsub : (Xf U B1 Lcap m).filter (fun i => B1 n < i.1)
      ⊆ Finset.Ioc (B1 n) (B1 m) ×ˢ Finset.Icc 1 (m / (U m + 1)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hm, hgt⟩ := hi
    rw [mem_Xf_iff] at hm
    have ha1 : 1 ≤ i.1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hm.1)
    have hb2 : i.2 ≤ m / (U m + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < U m + 1)]
      calc i.2 * (U m + 1) ≤ i.2 * i.1 := by
            have hle : U m + 1 ≤ i.1 := Nat.succ_le_of_lt hm.1
            exact Nat.mul_le_mul_left i.2 hle
        _ = i.1 * i.2 := Nat.mul_comm _ _
        _ ≤ m := hm.2.2.2.2
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨⟨hgt, hm.2.1⟩, ⟨hm.2.2.1.1, hb2⟩⟩
  calc ((Xf U B1 Lcap m).filter (fun i => B1 n < i.1)).card
      ≤ (Finset.Ioc (B1 n) (B1 m) ×ˢ Finset.Icc 1 (m / (U m + 1))).card :=
        Finset.card_le_card hsub
    _ = (B1 m - B1 n) * (m / (U m + 1)) := by
        rw [Finset.card_product]
        simp

/-- Rows of `Xf m` whose first coordinate is at most `U n`. -/
theorem low_card_le {U B1 Lcap : ℕ → ℕ} (n m : ℕ) :
    ((Xf U B1 Lcap m).filter (fun i => i.1 ≤ U n)).card
      ≤ (U n - U m) * (m / (U m + 1)) := by
  have hsub : (Xf U B1 Lcap m).filter (fun i => i.1 ≤ U n)
      ⊆ Finset.Ioc (U m) (min (U n) (B1 m)) ×ˢ Finset.Icc 1 (m / (U m + 1)) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨hm, hlow⟩ := hi
    rw [mem_Xf_iff] at hm
    have hb2 : i.2 ≤ m / (U m + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < U m + 1)]
      calc i.2 * (U m + 1) ≤ i.2 * i.1 := by
            have hle : U m + 1 ≤ i.1 := Nat.succ_le_of_lt hm.1
            exact Nat.mul_le_mul_left i.2 hle
        _ = i.1 * i.2 := Nat.mul_comm _ _
        _ ≤ m := hm.2.2.2.2
    rw [Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨⟨hm.1, le_min hlow hm.2.1⟩, ⟨hm.2.2.1.1, hb2⟩⟩
  calc ((Xf U B1 Lcap m).filter (fun i => i.1 ≤ U n)).card
      ≤ (Finset.Ioc (U m) (min (U n) (B1 m)) ×ˢ Finset.Icc 1 (m / (U m + 1))).card :=
        Finset.card_le_card hsub
    _ = (min (U n) (B1 m) - U m) * (m / (U m + 1)) := by
        rw [Finset.card_product]
        simp
    _ ≤ (U n - U m) * (m / (U m + 1)) := by
        have hmin : min (U n) (B1 m) ≤ U n := min_le_left _ _
        exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hmin _)

end B13XDrift
