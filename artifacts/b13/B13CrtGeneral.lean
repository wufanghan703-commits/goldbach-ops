import Mathlib
import Conjectures.Goldbach.B13CrtCount2

/-!
# General interval count for the b13 residue condition

For `t` with `g ∣ t` and `h ∣ (n - t)`, any two solutions in an interval
`[a, b)` with `b ≤ n` are congruent modulo `Nat.lcm g h`.  Hence the number
of such `t` is at most `(b - a) / lcm g h + 1`.

This is the general-interval form of `B13CrtCount.card_filter_dvd_le`; it is
the counting input for the `C` term of the frozen b13 statement.
-/

namespace B13CrtGeneral

/-- Two solutions differ by a multiple of `Nat.lcm g h`. -/
theorem lcm_dvd_sub {n g h t₁ t₂ : ℕ} (h12 : t₂ ≤ t₁) (hn : t₁ ≤ n) (hn2 : t₂ ≤ n)
    (hg1 : g ∣ t₁) (hg2 : g ∣ t₂) (hh1 : h ∣ (n - t₁)) (hh2 : h ∣ (n - t₂)) :
    Nat.lcm g h ∣ (t₁ - t₂) := by
  have hg : g ∣ t₁ - t₂ := Nat.dvd_sub hg1 hg2
  have hh : h ∣ t₁ - t₂ := by
    have hsub : h ∣ (n - t₂) - (n - t₁) := Nat.dvd_sub hh2 hh1
    have heq : (n - t₂) - (n - t₁) = t₁ - t₂ := by omega
    rwa [heq] at hsub
  exact Nat.lcm_dvd hg hh

/-- Congruence form. -/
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

/-- General interval count of solutions of `g ∣ t` and `h ∣ (n - t)`. -/
theorem card_dvd_le {n g h a b : ℕ} (hg : 0 < g) (hh : 0 < h) (hb : b ≤ n) :
    ((Finset.Ico a b).filter (fun t => g ∣ t ∧ h ∣ (n - t))).card
      ≤ (b - a) / Nat.lcm g h + 1 := by
  classical
  set S : Finset ℕ := (Finset.Ico a b).filter (fun t => g ∣ t ∧ h ∣ (n - t)) with hS
  have hL : 0 < Nat.lcm g h := Nat.lcm_pos hg hh
  have hsub : ∀ t ∈ S, a ≤ t ∧ t < b := by
    intro t ht
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
  have hmod : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≡ t₂ [MOD Nat.lcm g h] := by
    intro t₁ ht1 t₂ ht2
    obtain ⟨h1, hg1, hh1⟩ := Finset.mem_filter.mp ht1
    obtain ⟨h2, hg2, hh2⟩ := Finset.mem_filter.mp ht2
    have hb1 : t₁ < b := (Finset.mem_Ico.mp h1).2
    have hb2 : t₂ < b := (Finset.mem_Ico.mp h2).2
    have hn1 : t₁ ≤ n := le_of_lt (lt_of_lt_of_le hb1 hb)
    have hn2 : t₂ ≤ n := le_of_lt (lt_of_lt_of_le hb2 hb)
    rcases le_total t₂ t₁ with hle | hle
    · exact modEq_lcm hle hn1 hn2 hg1 hg2 hh1 hh2
    · exact (modEq_lcm hle hn2 hn1 hg2 hg1 hh2 hh1).symm
  exact GoldbachB13Crt.card_le_of_pairwise_modEq hL S hsub hmod


/-- Edge form: inside the nontrivial window (edge, n - edge) the count of
solutions of g | t, h | (n - t) is at most (n - 2 * edge) / lcm g h + 1. -/
theorem C_le_edge {n g h edge : ℕ} (hg : 0 < g) (hh : 0 < h) (h2 : 2 * edge ≤ n) :
    ((Finset.Ico (edge + 1) (n - edge)).filter (fun t => g ∣ t ∧ h ∣ (n - t))).card
      ≤ (n - 2 * edge) / Nat.lcm g h + 1 := by
  have hb : n - edge ≤ n := Nat.sub_le n edge
  have hcard := card_dvd_le (n := n) (g := g) (h := h) (a := edge + 1) (b := n - edge) hg hh hb
  have hsub : n - edge - (edge + 1) ≤ n - 2 * edge := by omega
  have hle : (n - edge - (edge + 1)) / Nat.lcm g h ≤ (n - 2 * edge) / Nat.lcm g h :=
    Nat.div_le_div_right hsub
  exact le_trans hcard (by omega)

end B13CrtGeneral