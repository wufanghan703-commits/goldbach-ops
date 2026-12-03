import Mathlib

/-!
# Periodicity of the b13 counting set

Solutions of `g | t`, `h | (n - t)` are periodic with period `lcm g h`.
-/

namespace B13CrtPeriod

/-- Adding the period `lcm g h` preserves membership in the window. -/
theorem add_lcm_mem {n g h edge t : ℕ}
    (ht : edge < t) (htL : t + Nat.lcm g h < n - edge)
    (hgt : g ∣ t) (hht : h ∣ (n - t)) :
    edge < t + Nat.lcm g h ∧ t + Nat.lcm g h < n - edge ∧
      g ∣ (t + Nat.lcm g h) ∧ h ∣ (n - (t + Nat.lcm g h)) := by
  have hgL : g ∣ Nat.lcm g h := Nat.dvd_lcm_left g h
  have hhL : h ∣ Nat.lcm g h := Nat.dvd_lcm_right g h
  refine ⟨by omega, htL, dvd_add hgt hgL, ?_⟩
  have hsub : n - (t + Nat.lcm g h) = (n - t) - Nat.lcm g h := by omega
  rw [hsub]
  exact Nat.dvd_sub hht hhL

end B13CrtPeriod
