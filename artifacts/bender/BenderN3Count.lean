import Mathlib

namespace BenderCnt

variable {q : ℕ} [Fact q.Prime]

theorem units_card : Nat.card (ZMod q)ˣ = q - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]

theorem cube_range_card (h3 : 3 ∣ q - 1) :
    Nat.card (MonoidHom.range (powMonoidHom 3 : (ZMod q)ˣ →* (ZMod q)ˣ)) = (q - 1) / 3 := by
  rw [IsCyclic.card_powMonoidHom_range, units_card, Nat.gcd_eq_right h3]

theorem two_dvd_odd (h : Odd q) : 2 ∣ q - 1 := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

theorem sq_range_card (hq2 : q ≠ 2) :
    Nat.card (MonoidHom.range (powMonoidHom 2 : (ZMod q)ˣ →* (ZMod q)ˣ)) = (q - 1) / 2 := by
  have hodd : Odd q := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact Nat.odd_iff.mpr h
  rw [IsCyclic.card_powMonoidHom_range, units_card, Nat.gcd_eq_right (two_dvd_odd hodd)]

/-- pigeonhole for two Finsets -/
theorem inter_nonempty_of_card_add_gt {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (h : Fintype.card α < A.card + B.card) : (A ∩ B).Nonempty := by
  by_contra hne
  have hempty : A ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hunion : A.card + B.card = (A ∪ B).card := by
    have hcard := Finset.card_union_add_card_inter A B
    rw [hempty, Finset.card_empty, add_zero] at hcard
    exact hcard.symm
  have hle : (A ∪ B).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

end BenderCnt