import Mathlib
import Conjectures.Goldbach.B13CrtExist

/-!
# A hit in the b13 window

If `2 * edge <= n`, `lcm g h + 2 * edge < n` and `gcd g h | n`, then the
window `(edge, n - edge)` contains a solution of `g | t`, `h | (n - t)`.
-/

namespace B13CrtWindowHit

open B13CrtExist

theorem exists_in_window {n g h edge : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hd : Nat.gcd g h ∣ n) (h2edge : 2 * edge ≤ n)
    (hLe : Nat.lcm g h + 2 * edge < n) :
    ∃ t, edge < t ∧ t < n - edge ∧ t ≤ edge + Nat.lcm g h ∧ g ∣ t ∧ h ∣ (n - t) := by
  obtain ⟨t₀, ht₀L, hgt, hht⟩ := exists_solution hg hh hd
  set L := Nat.lcm g h with hLdef
  have hLpos : 0 < L := Nat.lcm_pos hg hh
  have hLt : t₀ < L := by simpa [hLdef] using ht₀L
  have hgL : g ∣ L := Nat.dvd_lcm_left g h
  have hhL : h ∣ L := Nat.dvd_lcm_right g h
  by_cases hcase : edge < t₀
  · have htlt : t₀ < n - edge := by omega
    exact ⟨t₀, hcase, htlt, by omega, by simpa [hLdef] using hgt, by simpa [hLdef] using hht⟩
  · push Not at hcase
    set k := (edge - t₀) / L + 1 with hkdef
    set t := t₀ + k * L with htdef
    have hkL : k * L = (edge - t₀) / L * L + L := by
      rw [hkdef, Nat.add_mul, one_mul]
    have hmod : L * ((edge - t₀) / L) + (edge - t₀) % L = edge - t₀ := Nat.div_add_mod _ _
    have hlt : (edge - t₀) % L < L := Nat.mod_lt _ hLpos
    have hmulcomm : (edge - t₀) / L * L = L * ((edge - t₀) / L) := Nat.mul_comm _ _
    have hkey : edge - t₀ < k * L := by
      have h1 : edge - t₀ < L * ((edge - t₀) / L) + L := by omega
      have h2 : L * ((edge - t₀) / L) + L = k * L := by
        rw [← hmulcomm, ← hkL]
      rw [← h2]
      exact h1
    have hsum : t₀ + (edge - t₀) = edge := Nat.add_sub_of_le hcase
    have ht_gt : edge < t := by omega
    have hle : (edge - t₀) / L * L ≤ edge - t₀ := Nat.div_mul_le_self _ _
    have ht_le : t ≤ edge + L := by omega
    have ht_lt : t < n - edge := by omega
    have hgt' : g ∣ t := by
      have hmiddle : g ∣ k * L := Dvd.dvd.mul_left hgL k
      simpa [t] using dvd_add hgt hmiddle
    have hht' : h ∣ (n - t) := by
      have hLk : h ∣ k * L := Dvd.dvd.mul_left hhL k
      have hsub : n - t = (n - t₀) - k * L := by
        have ht_le_n : t ≤ n := by omega
        omega
      rw [hsub]
      exact Nat.dvd_sub hht hLk
    exact ⟨t, ht_gt, ht_lt, ht_le, hgt', hht'⟩

end B13CrtWindowHit
