import Mathlib
import Conjectures.Goldbach.B13CrtWindowHit

/-!
# Lower bound for the b13 counting expression

In the nontrivial regime `lcm g h + 2 * edge < n` the counting expression
`C n g h` is at least `(n - 2 * edge) / lcm g h - 1`: the solutions are
periodic with period `lcm g h`, and a hit in the window is supplied by
`B13CrtWindowHit.exists_in_window`.
-/

namespace B13CrtLower

open B13CrtWindowHit

theorem card_ge_window {n g h edge : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hd : Nat.gcd g h ∣ n) (h2edge : 2 * edge ≤ n)
    (hLe : Nat.lcm g h + 2 * edge < n) :
    (n - 2 * edge) / Nat.lcm g h - 1 ≤
      ((Finset.Ico (edge + 1) (n - edge)).filter (fun t => g ∣ t ∧ h ∣ (n - t))).card := by
  obtain ⟨t, ht_gt, ht_lt, ht_le, hgt, hht⟩ := exists_in_window hg hh hd h2edge hLe
  set L := Nat.lcm g h with hLdef
  have hLpos : 0 < L := Nat.lcm_pos hg hh
  have hgL : g ∣ L := Nat.dvd_lcm_left g h
  have hhL : h ∣ L := Nat.dvd_lcm_right g h
  have ht_le_n : t ≤ n - edge - 1 := by omega
  set q := (n - edge - 1 - t) / L with hqdef
  set K := q + 1 with hKdef
  set S := (Finset.Ico (edge + 1) (n - edge)).filter (fun t => g ∣ t ∧ h ∣ (n - t)) with hSdef
  have hqL : q * L ≤ n - edge - 1 - t := by
    rw [hqdef]
    exact Nat.div_mul_le_self _ _
  have hmaps : Set.MapsTo (fun k => t + k * L) (↑(Finset.range K)) (↑S) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_range] at hk
    rw [hSdef, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    have hkq : k ≤ q := by simpa [hKdef] using hk
    have hkL : k * L ≤ q * L := Nat.mul_le_mul_right L hkq
    have hkL' : k * L ≤ n - edge - 1 - t := le_trans hkL hqL
    have hge : edge + 1 ≤ t + k * L :=
      le_trans ht_gt (Nat.le_add_right t (k * L))
    have hsum : t + (n - edge - 1 - t) = n - edge - 1 := Nat.add_sub_of_le ht_le_n
    have hlt_le : t + k * L ≤ n - edge - 1 := by
      calc t + k * L ≤ t + (n - edge - 1 - t) := Nat.add_le_add_left hkL' t
        _ = n - edge - 1 := hsum
    have hlt : t + k * L < n - edge :=
      lt_of_le_of_lt hlt_le (Nat.sub_lt (by omega) (by omega))
    have hdivg : g ∣ t + k * L := dvd_add hgt (Dvd.dvd.mul_left hgL k)
    have hdivh : h ∣ (n - (t + k * L)) := by
      have hsub : n - (t + k * L) = (n - t) - k * L := (Nat.sub_sub n t (k * L)).symm
      rw [hsub]
      exact Nat.dvd_sub hht (Dvd.dvd.mul_left hhL k)
    exact ⟨⟨hge, hlt⟩, hdivg, hdivh⟩
  have hinj : Set.InjOn (fun k => t + k * L) (↑(Finset.range K)) := by
    intro a _ b _ hab
    have hab2 : a * L = b * L := Nat.add_left_cancel hab
    exact Nat.mul_right_cancel hLpos hab2
  have hKle : K ≤ S.card := by
    have h := Finset.card_le_card_of_injOn (fun k => t + k * L) hmaps hinj
    simpa [Finset.card_range] using h
  have hmono : n - 2 * edge - 1 - L ≤ n - edge - 1 - t := by omega
  have hq2 : (n - 2 * edge - 1 - L) / L ≤ q := by
    rw [hqdef]
    exact Nat.div_le_div_right hmono
  have hm_ge : L + 1 ≤ n - 2 * edge := by omega
  have hm_eq : n - 2 * edge = (n - 2 * edge - 1 - L) + (L + 1) := by omega
  have h1 : n - 2 * edge - 1 - L ≤
      L * ((n - 2 * edge - 1 - L) / L) + (L - 1) :=
    (Nat.div_le_iff_le_mul_add_pred (b := L) hLpos).mp le_rfl
  have hmul : L * (((n - 2 * edge - 1 - L) / L) + 2) =
      L * ((n - 2 * edge - 1 - L) / L) + L * 2 := by rw [Nat.mul_add]
  have h2 : n - 2 * edge ≤
      L * (((n - 2 * edge - 1 - L) / L) + 2) + (L - 1) := by
    rw [hmul]
    omega
  have hstep : (n - 2 * edge) / L ≤ ((n - 2 * edge - 1 - L) / L) + 2 :=
    (Nat.div_le_iff_le_mul_add_pred (b := L) hLpos).mpr h2
  have harith : (n - 2 * edge) / L - 1 ≤ K := by simp [hKdef]; omega
  exact le_trans harith hKle

end B13CrtLower
