import Mathlib
import Conjectures.Goldbach.B13FarCountHit

/-!
# b13: movement of a single counting row, and surviving rows

Two small pieces used when comparing the residual at `n` and at `n+2j`:

* each row's count `C n g h` is at most one, so its integer displacement
  between two targets is at most one;
* rows common to `X n` and `X (n+2j)` number at least `|X n|` minus the lost
  rows.
-/

open Finset

namespace B13RowDisplacement

/-- The counting expression `C n g h` of the frozen statement. -/
def C (n g h : ℕ) : ℕ := ((Finset.Ico 1 n).filter (fun t => g ∣ t ∧ h ∣ (n - t))).card

theorem C_le_one {n g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hL : n - 1 < Nat.lcm g h) : C n g h ≤ 1 :=
  B13FarCountHit.card_hit_le_one hg hh hL

/-- The integer displacement of a single row between two targets is at most
one. -/
theorem int_displacement_le_one {n m g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hn : n - 1 < Nat.lcm g h) (hm : m - 1 < Nat.lcm g h) :
    |((C n g h : ℤ) - (C m g h : ℤ))| ≤ 1 := by
  have h1 : (C n g h : ℤ) ≤ 1 := by exact_mod_cast C_le_one hg hh hn
  have h2 : (C m g h : ℤ) ≤ 1 := by exact_mod_cast C_le_one hg hh hm
  have h1' : (0 : ℤ) ≤ C n g h := by positivity
  have h2' : (0 : ℤ) ≤ C m g h := by positivity
  rw [abs_sub_le_iff]
  constructor <;> omega

/-- Rows surviving from `X n` into `X m` number at least `X n` minus the
lost rows. -/
theorem card_inter_eq_card_sub_sdiff {α : Type*} [DecidableEq α] (X Y : Finset α) :
    (X ∩ Y).card = X.card - (X \ Y).card := by
  have h := Finset.card_sdiff_add_card_inter X Y
  omega

end B13RowDisplacement