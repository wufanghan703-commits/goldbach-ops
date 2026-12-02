import Mathlib

/-!
# Residue-class structure of the b13 counting expression

The frozen b13 statement counts `t ∈ [1, n-1]` with `g ∣ t`, `h ∣ (n - t)`
and edge conditions.  Any two such solutions are congruent modulo
`lcm g h`; this is the arithmetic-progression structure behind the exact
count in the nondegenerate range `n > 2^64`.
-/

namespace B13CrtResidue

/-- Two solutions of `g ∣ t`, `h ∣ n - t` in `[1, n]` differ by a multiple
of `lcm g h`. -/
theorem lcm_dvd_sub {n g h t₁ t₂ : ℕ} (h12 : t₂ ≤ t₁) (hn : t₁ ≤ n) (hn2 : t₂ ≤ n)
    (hg1 : g ∣ t₁) (hg2 : g ∣ t₂) (hh1 : h ∣ (n - t₁)) (hh2 : h ∣ (n - t₂)) :
    Nat.lcm g h ∣ (t₁ - t₂) := by
  have hg : g ∣ t₁ - t₂ := Nat.dvd_sub hg1 hg2
  have hh : h ∣ t₁ - t₂ := by
    have hsub : h ∣ (n - t₂) - (n - t₁) := Nat.dvd_sub hh2 hh1
    have heq : (n - t₂) - (n - t₁) = t₁ - t₂ := by omega
    rwa [heq] at hsub
  exact Nat.lcm_dvd hg hh

/-- Congruence version: two solutions are congruent modulo `lcm g h`. -/
theorem modEq_lcm {n g h t₁ t₂ : ℕ} (h12 : t₂ ≤ t₁) (hn : t₁ ≤ n) (hn2 : t₂ ≤ n)
    (hg1 : g ∣ t₁) (hg2 : g ∣ t₂) (hh1 : h ∣ (n - t₁)) (hh2 : h ∣ (n - t₂)) :
    t₁ ≡ t₂ [MOD Nat.lcm g h] := by
  have hd : Nat.lcm g h ∣ t₁ - t₂ := lcm_dvd_sub h12 hn hn2 hg1 hg2 hh1 hh2
  have hdZ : ((Nat.lcm g h : ℕ) : ℤ) ∣ ((t₁ : ℕ) : ℤ) - ((t₂ : ℕ) : ℤ) := by
    exact_mod_cast hd
  have hneg : ((Nat.lcm g h : ℕ) : ℤ) ∣ ((t₂ : ℕ) : ℤ) - ((t₁ : ℕ) : ℤ) := by
    rw [show (((t₂ : ℕ) : ℤ) - ((t₁ : ℕ) : ℤ)) = -((((t₁ : ℕ) : ℤ) - ((t₂ : ℕ) : ℤ))) by ring]
    exact dvd_neg.mpr hdZ
  exact Nat.modEq_iff_dvd.mpr hneg

end B13CrtResidue
