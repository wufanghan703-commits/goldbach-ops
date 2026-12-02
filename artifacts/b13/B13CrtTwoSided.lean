import Mathlib

/-!
# Exact count of one residue class inside an interval

If `t₀` is the smallest element `≥ a` of the residue class `t₀ mod L`
(i.e. `a ≤ t₀ < a + L`), then inside `[a, b)` the class has exactly
`(b - 1 - t₀) / L + 1` elements.

Together with `card_le_of_pairwise_modEq` this pins the counting error of the
b13 `C n g h` filter to `O(1)`.
-/

namespace GoldbachB13Crt

open Finset

/-- Exact cardinality of the residue class of `t₀` inside `[a, b)`. -/
theorem card_filter_modEq_eq {L a b t₀ : ℕ} (hL : 0 < L) (ha : a ≤ t₀)
    (ht₀ : t₀ < a + L) (hb : t₀ < b) :
    ((Finset.Ico a b).filter (fun t => t ≡ t₀ [MOD L])).card
      = (b - 1 - t₀) / L + 1 := by
  classical
  set S := (Finset.Ico a b).filter (fun t => t ≡ t₀ [MOD L]) with hS
  have hmem : ∀ t, t ∈ S ↔ a ≤ t ∧ t < b ∧ t ≡ t₀ [MOD L] := by
    intro t
    simp only [hS, Finset.mem_filter, Finset.mem_Ico, and_assoc]
  have hge : ∀ t ∈ S, t₀ ≤ t := by
    intro t ht
    have ht' := (hmem t).mp ht
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < t₀ - t := Nat.sub_pos_of_lt hlt
    have hdvd : L ∣ t₀ - t := (ht'.2.2).dvd'
    have hLle : L ≤ t₀ - t := Nat.le_of_dvd hpos hdvd
    have hta : a ≤ t := ht'.1
    omega
  have hinj : Set.InjOn (fun t => (t - t₀) / L) (↑S : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    have heq' : (t1 - t₀) / L = (t2 - t₀) / L := heq
    have h1 : t₀ ≤ t1 := hge t1 ht1
    have h2 : t₀ ≤ t2 := hge t2 ht2
    have hd1 : L ∣ t1 - t₀ := ((hmem t1).mp ht1).2.2.symm.dvd'
    have hd2 : L ∣ t2 - t₀ := ((hmem t2).mp ht2).2.2.symm.dvd'
    have e1 : (t1 - t₀) / L * L = t1 - t₀ := Nat.div_mul_cancel hd1
    have e2 : (t2 - t₀) / L * L = t2 - t₀ := Nat.div_mul_cancel hd2
    have hsub : t1 - t₀ = t2 - t₀ := by
      calc t1 - t₀ = (t1 - t₀) / L * L := e1.symm
        _ = (t2 - t₀) / L * L := by rw [heq']
        _ = t2 - t₀ := e2
    omega
  have himage : S.image (fun t => (t - t₀) / L) = Finset.range ((b - 1 - t₀) / L + 1) := by
    apply Finset.Subset.antisymm
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
      obtain ⟨t, ht, rfl⟩ := hk
      have ht' := (hmem t).mp ht
      have h3 : t - t₀ ≤ b - 1 - t₀ := by
        have h4 : t₀ ≤ t := hge t ht
        omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right h3)
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hk' : k ≤ (b - 1 - t₀) / L := Nat.lt_succ_iff.mp hk
      have hdivle : ((b - 1 - t₀) / L) * L ≤ b - 1 - t₀ := Nat.div_mul_le_self _ _
      refine Finset.mem_image.mpr ⟨t₀ + k * L, ?_, ?_⟩
      · refine (hmem _).mpr ⟨?_, ?_, ?_⟩
        · omega
        · have : k * L ≤ ((b - 1 - t₀) / L) * L := Nat.mul_le_mul_right L hk'
          omega
        · have hzero : k * L ≡ 0 [MOD L] := (dvd_mul_left L k).modEq_zero_nat
          simpa using (Nat.ModEq.refl t₀).add hzero
      · have hsub : t₀ + k * L - t₀ = k * L := Nat.add_sub_cancel_left _ _
        rw [hsub, Nat.mul_comm, Nat.mul_div_right k hL]
  rw [← Finset.card_image_of_injOn hinj, himage, Finset.card_range]

end GoldbachB13Crt
