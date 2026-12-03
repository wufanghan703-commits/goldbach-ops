import Mathlib
import Conjectures.Goldbach.B13CrtGeneral
import Conjectures.Goldbach.B13CrtDeviation
import Conjectures.Goldbach.B13FarCountHit

/-!
# Shape of the statement's counting expression

The frozen statement defines

`C n g h = #(Icc 1 (n-1)).filter (fun t => g ∣ t ∧ h ∣ (n-t) ∧ edge n < t ∧ edge n < n-t)`.

This file identifies the edge-constrained window with the `Ico (edge+1) (n-edge)`
window used by the generic counting lemmas (`B13CrtGeneral`, `B13FarCountHit`),
so those bounds transfer to the statement's `C`.
-/

namespace B13CrtShape

open Finset

/-- The edge-constrained window inside `Icc 1 (n-1)` is the `Ico` window. -/
theorem filter_window_eq_ico {n edge : ℕ} (h1 : 1 ≤ n) (he : edge < n) :
    ((Finset.Icc 1 (n - 1)).filter (fun t => edge < t ∧ edge < n - t))
      = ((Finset.Ico (edge + 1) (n - edge)).filter (fun _ => True)) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, and_true]
  omega

/-- Same window with the divisibility conditions, as a set. -/
theorem filter_window_dvd_eq_ico {n edge g h : ℕ} (h1 : 1 ≤ n) (he : edge < n) :
    ((Finset.Icc 1 (n - 1)).filter (fun t => g ∣ t ∧ h ∣ (n - t) ∧ edge < t ∧ edge < n - t))
      = ((Finset.Ico (edge + 1) (n - edge)).filter (fun t => g ∣ t ∧ h ∣ (n - t))) := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨ht1, htn⟩, hg, hh, hed, hed'⟩
    exact ⟨⟨by omega, by omega⟩, hg, hh⟩
  · rintro ⟨⟨ht1, htn⟩, hg, hh⟩
    exact ⟨⟨by omega, by omega⟩, hg, hh, by omega, by omega⟩

/-- `C n g h` is bounded by one when `lcm g h > n - 1` (statement shape). -/
theorem C_le_one_window {n g h edge : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hL : n - 1 < Nat.lcm g h) (h1 : 1 ≤ n) (he : edge < n) :
    ((Finset.Icc 1 (n - 1)).filter
        (fun t => g ∣ t ∧ h ∣ (n - t) ∧ edge < t ∧ edge < n - t)).card ≤ 1 := by
  rw [filter_window_dvd_eq_ico h1 he]
  have hsub : ((Finset.Ico (edge + 1) (n - edge)).filter (fun t => g ∣ t ∧ h ∣ (n - t)))
      ⊆ ((Finset.Ico 1 n).filter (fun t => g ∣ t ∧ h ∣ (n - t))) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, ht.2⟩
  exact le_trans (Finset.card_le_card hsub) (B13FarCountHit.card_hit_le_one hg hh hL)

/-- `C n g h` is at most `(n - 2*edge)/lcm + 1` (statement shape). -/
theorem C_le_main_window {n g h edge : ℕ} (hg : 0 < g) (hh : 0 < h)
    (h1 : 1 ≤ n) (he : edge < n) (h2edge : 2 * edge ≤ n) :
    ((Finset.Icc 1 (n - 1)).filter
        (fun t => g ∣ t ∧ h ∣ (n - t) ∧ edge < t ∧ edge < n - t)).card ≤
      (n - 2 * edge) / Nat.lcm g h + 1 := by
  rw [filter_window_dvd_eq_ico h1 he]
  exact B13CrtGeneral.C_le_edge hg hh h2edge

/-- `C n g h` differs from `(n - 2*edge)/lcm g h` by at most one (statement shape). -/
theorem C_close_main_window {n g h edge : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hd : Nat.gcd g h ∣ n) (h1 : 1 ≤ n) (he : edge < n) (h2edge : 2 * edge ≤ n)
    (hLe : Nat.lcm g h + 2 * edge < n) :
    |((((Finset.Icc 1 (n - 1)).filter
          (fun t => g ∣ t ∧ h ∣ (n - t) ∧ edge < t ∧ edge < n - t)).card : ℕ) : ℤ) -
        (((n - 2 * edge) / Nat.lcm g h : ℕ) : ℤ)| ≤ 1 := by
  rw [filter_window_dvd_eq_ico h1 he]
  exact B13CrtDeviation.card_close_main hg hh hd h2edge hLe

end B13CrtShape
