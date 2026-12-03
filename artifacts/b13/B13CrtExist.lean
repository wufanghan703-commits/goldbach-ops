import Mathlib

/-!
# Existence of solutions of the b13 congruence system

For `g, h > 0` with `gcd g h | n` there is a solution of
`g | t` and `h | (n - t)` inside `[0, lcm g h)`: the Chinese remainder
theorem applied to `t ≡ 0 (mod g)` and `t ≡ n (mod h)`.
-/

namespace B13CrtExist

/-- A solution of the b13 congruence system lies in every period `lcm g h`. -/
theorem exists_solution {n g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hd : Nat.gcd g h ∣ n) :
    ∃ t, t < Nat.lcm g h ∧ g ∣ t ∧ h ∣ (n - t) := by
  have hmod : (0 : ℕ) ≡ n [MOD Nat.gcd g h] := (Nat.modEq_zero_iff_dvd.mpr hd).symm
  obtain ⟨k, hkg, hkh⟩ := Nat.chineseRemainder' (m := h) (n := g) (a := 0) (b := n) hmod
  have hLpos : 0 < Nat.lcm g h := Nat.lcm_pos hg hh
  have hmodL : k % Nat.lcm g h ≡ k [MOD Nat.lcm g h] := Nat.mod_modEq k _
  have hgL : g ∣ Nat.lcm g h := Nat.dvd_lcm_left g h
  have hhL : h ∣ Nat.lcm g h := Nat.dvd_lcm_right g h
  refine ⟨k % Nat.lcm g h, Nat.mod_lt _ hLpos, ?_, ?_⟩
  · have h1 : k % Nat.lcm g h ≡ 0 [MOD g] :=
      (hmodL.of_dvd hgL).trans hkg
    exact Nat.modEq_zero_iff_dvd.mp h1
  · have h2 : k % Nat.lcm g h ≡ n [MOD h] := (hmodL.of_dvd hhL).trans hkh
    by_cases htn : k % Nat.lcm g h ≤ n
    · exact (Nat.modEq_iff_dvd' htn).mp h2
    · have hnt : n ≤ k % Nat.lcm g h := le_of_lt (Nat.lt_of_not_le htn)
      rw [Nat.sub_eq_zero_of_le hnt]
      exact dvd_zero h

end B13CrtExist
