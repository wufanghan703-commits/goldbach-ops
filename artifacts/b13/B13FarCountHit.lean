import Mathlib
import Conjectures.Goldbach.B13CrtCount2

/-!
# b13: at most one hit per row

For `g, h > 0` with `lcm g h > n - 1`, the count
`C n g h = #{t ∈ [1, n-1] : g ∣ t ∧ h ∣ (n - t)}` is at most one: any two
hits are congruent modulo `lcm g h`, and the interval is shorter than that.
This is the unconditional Lean form of the engine-checked `C ≤ 1` fact that
the b13 discussion relies on.
-/

open Finset

namespace B13FarCountHit

private theorem lcm_dvd_sub {n g h t₁ t₂ : ℕ} (h12 : t₂ ≤ t₁) (hn : t₁ ≤ n) (hn2 : t₂ ≤ n)
    (hg1 : g ∣ t₁) (hg2 : g ∣ t₂) (hh1 : h ∣ (n - t₁)) (hh2 : h ∣ (n - t₂)) :
    Nat.lcm g h ∣ (t₁ - t₂) := by
  have hg : g ∣ t₁ - t₂ := Nat.dvd_sub hg1 hg2
  have hh : h ∣ t₁ - t₂ := by
    have hsub : h ∣ (n - t₂) - (n - t₁) := Nat.dvd_sub hh2 hh1
    have heq : (n - t₂) - (n - t₁) = t₁ - t₂ := by omega
    rwa [heq] at hsub
  exact Nat.lcm_dvd hg hh

private theorem modEq_lcm {n g h t₁ t₂ : ℕ} (h12 : t₂ ≤ t₁) (hn : t₁ ≤ n) (hn2 : t₂ ≤ n)
    (hg1 : g ∣ t₁) (hg2 : g ∣ t₂) (hh1 : h ∣ (n - t₁)) (hh2 : h ∣ (n - t₂)) :
    t₁ ≡ t₂ [MOD Nat.lcm g h] := by
  have hd : Nat.lcm g h ∣ t₁ - t₂ := lcm_dvd_sub h12 hn hn2 hg1 hg2 hh1 hh2
  have hdZ : ((Nat.lcm g h : ℕ) : ℤ) ∣ ((t₁ : ℕ) : ℤ) - ((t₂ : ℕ) : ℤ) := by
    exact_mod_cast hd
  have hneg : ((Nat.lcm g h : ℕ) : ℤ) ∣ ((t₂ : ℕ) : ℤ) - ((t₁ : ℕ) : ℤ) := by
    rw [show (((t₂ : ℕ) : ℤ) - ((t₁ : ℕ) : ℤ))
      = -((((t₁ : ℕ) : ℤ) - ((t₂ : ℕ) : ℤ))) by ring]
    exact dvd_neg.mpr hdZ
  exact Nat.modEq_iff_dvd.mpr hneg

/-- At most one `t ∈ [1, n-1]` is divisible by `g` with `n - t` divisible by
`h`, provided `lcm g h > n - 1`. -/
theorem card_hit_le_one {n g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hL : n - 1 < Nat.lcm g h) :
    ((Finset.Ico 1 n).filter (fun t => g ∣ t ∧ h ∣ (n - t))).card ≤ 1 := by
  set S : Finset ℕ := (Finset.Ico 1 n).filter (fun t => g ∣ t ∧ h ∣ (n - t)) with hS
  have hpair : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≡ t₂ [MOD Nat.lcm g h] := by
    intro t₁ h1 t₂ h2
    rw [hS, Finset.mem_filter, Finset.mem_Ico] at h1 h2
    obtain ⟨⟨h1a, h1b⟩, hg1, hh1⟩ := h1
    obtain ⟨⟨h2a, h2b⟩, hg2, hh2⟩ := h2
    rcases le_total t₂ t₁ with hle | hle
    · exact modEq_lcm hle (le_of_lt h1b) (le_of_lt h2b) hg1 hg2 hh1 hh2
    · exact (modEq_lcm hle (le_of_lt h2b) (le_of_lt h1b) hg2 hg1 hh2 hh1).symm
  have hbound := GoldbachB13Crt.card_le_of_pairwise_modEq (L := Nat.lcm g h) (a := 1) (b := n)
    (by omega) S (fun t ht => by
      rw [hS, Finset.mem_filter, Finset.mem_Ico] at ht
      exact ⟨ht.1.1, ht.1.2⟩) hpair
  have hdiv : (n - 1) / Nat.lcm g h = 0 := Nat.div_eq_of_lt hL
  rw [hdiv] at hbound
  omega

end B13FarCountHit