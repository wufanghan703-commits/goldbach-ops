import Mathlib

/-!
# Counting a residue class inside an interval

If a finite set of naturals lies in `[a, b)` and all its elements are pairwise
congruent modulo `L > 0`, then it has at most `(b - a) / L + 1` elements.

This is the counting engine behind the b13 `farCount` decomposition: the
`C n g h` filter counts one residue class modulo `lcm g h` inside
`(edge, n - edge)`.
-/

namespace GoldbachB13Crt

open Finset

/-- Pairwise-congruent sets inside `[a, b)` have at most `(b - a) / L + 1`
elements. -/
theorem card_le_of_pairwise_modEq {L a b : ℕ} (hL : 0 < L) (S : Finset ℕ)
    (hsub : ∀ t ∈ S, a ≤ t ∧ t < b)
    (hmod : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≡ t₂ [MOD L]) :
    S.card ≤ (b - a) / L + 1 := by
  classical
  by_cases hne : S.Nonempty
  · set m := S.min' hne with hm_def
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_le : ∀ t ∈ S, m ≤ t := fun t ht => Finset.min'_le S t ht
    have hma : a ≤ m := (hsub m hm_mem).1
    have hdvd : ∀ t ∈ S, L ∣ (t - m) := by
      intro t ht
      have hmt : m ≤ t := hm_le t ht
      have hmodeq : m ≡ t [MOD L] := (hmod t ht m hm_mem).symm
      exact (Nat.modEq_iff_dvd' hmt).mp hmodeq
    have hinj : Set.InjOn (fun t => (t - m) / L) (↑S : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have h1 := hdvd t1 ht1
      have h2 := hdvd t2 ht2
      have e1 : (t1 - m) / L * L = t1 - m := Nat.div_mul_cancel h1
      have e2 : (t2 - m) / L * L = t2 - m := Nat.div_mul_cancel h2
      have heq' : (t1 - m) / L = (t2 - m) / L := heq
      have hle1 : m ≤ t1 := hm_le t1 ht1
      have hle2 : m ≤ t2 := hm_le t2 ht2
      have hsub' : t1 - m = t2 - m := by
        calc t1 - m = (t1 - m) / L * L := e1.symm
          _ = (t2 - m) / L * L := by rw [heq']
          _ = t2 - m := e2
      omega
    calc S.card = (S.image (fun t => (t - m) / L)).card := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ (Finset.range ((b - a) / L + 1)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
            obtain ⟨t, ht, rfl⟩ := hx
            have ht' := hsub t ht
            have h3 : t - m ≤ b - a :=
              le_trans (Nat.sub_le_sub_right (le_of_lt ht'.2) m) (Nat.sub_le_sub_left hma b)
            exact Nat.lt_succ_of_le (Nat.div_le_div_right h3)
        _ = (b - a) / L + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

end GoldbachB13Crt
