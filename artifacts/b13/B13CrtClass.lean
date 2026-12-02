import Conjectures.Goldbach.B13CrtCount3
import Conjectures.Goldbach.B13CrtTwoSided

/-!
# b13: residue-class shift bound

Shifting the residue class by less than the modulus changes the number of
elements in a window by at most one.  Together with `B13CrtWindow` this gives the
two elementary ingredients of the displacement reduction: extending the window
costs `O(j/L+1)` points, shifting the class costs `O(1)` points.
-/

open Finset

namespace B13CrtClass

/-- Quotients by `L` of two numbers that are within `L-1` of each other differ
by at most one. -/
lemma div_le_div_add_one {L x y : ℕ} (hL : 0 < L) (h : x ≤ y + (L - 1)) :
    x / L ≤ y / L + 1 := by
  have hz : (L - 1) / L = 0 := Nat.div_eq_of_lt (Nat.sub_lt hL (by norm_num))
  have hstep : (y + (L - 1)) / L ≤ y / L + (L - 1) / L + 1 :=
    Nat.add_div_le_div_add_div_add_one y (L - 1) L
  rw [hz] at hstep
  exact le_trans (Nat.div_le_div_right h) (le_trans hstep (le_of_eq (by omega)))

/-- Two offsets in the same length-`L` window give counts that differ by at
most one. -/
theorem card_class_shift_le {L a b r r' : ℕ} (hL : 0 < L)
    (ha : a ≤ r) (hr : r < a + L) (ha' : a ≤ r') (hr' : r' < a + L)
    (hb : r < b) (hb' : r' < b) :
    ((Finset.Ico a b).filter (fun t => t ≡ r [MOD L])).card
        ≤ ((Finset.Ico a b).filter (fun t => t ≡ r' [MOD L])).card + 1 ∧
      ((Finset.Ico a b).filter (fun t => t ≡ r' [MOD L])).card
        ≤ ((Finset.Ico a b).filter (fun t => t ≡ r [MOD L])).card + 1 := by
  rw [GoldbachB13Crt.card_filter_modEq_eq hL ha hr hb,
    GoldbachB13Crt.card_filter_modEq_eq hL ha' hr' hb']
  have h1 : b - 1 - r ≤ b - 1 - r' + (L - 1) := by omega
  have h2 : b - 1 - r' ≤ b - 1 - r + (L - 1) := by omega
  constructor
  · have := div_le_div_add_one (L := L) (x := b - 1 - r) (y := b - 1 - r') hL h1
    omega
  · have := div_le_div_add_one (L := L) (x := b - 1 - r') (y := b - 1 - r) hL h2
    omega

end B13CrtClass
