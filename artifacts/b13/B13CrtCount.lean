import Mathlib

/-
Counting lemma used by the B13 arithmetic probes: the number of `t` in `[1, n)`
with `g | t` and `h | (n - t)` is at most `(n - 1) / lcm g h + 1`.
-/

namespace GoldbachB13Crt

open Finset

theorem card_filter_dvd_le (n g h : ℕ) (hg : 0 < g) (hh : 0 < h) :
    ((Finset.Ico 1 n).filter (fun t => g ∣ t ∧ h ∣ (n - t))).card
      ≤ (n - 1) / Nat.lcm g h + 1 := by
  classical
  set L := Nat.lcm g h with hL
  have hL0 : 0 < L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hg.ne' hh.ne')
  set S := (Finset.Ico 1 n).filter (fun t => g ∣ t ∧ h ∣ (n - t)) with hS
  by_cases hne : S.Nonempty
  · set m := S.min' hne with hm_def
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_le : ∀ t ∈ S, m ≤ t := fun t ht => Finset.min'_le S t ht
    have hm_props : g ∣ m ∧ h ∣ (n - m) := by
      have := hm_mem
      simp only [hS, Finset.mem_filter, Finset.mem_Ico] at this
      exact this.2
    have hdvd : ∀ t ∈ S, L ∣ (t - m) := by
      intro t ht
      have ht' := ht
      simp only [hS, Finset.mem_filter, Finset.mem_Ico] at ht'
      obtain ⟨⟨_, _⟩, htg, hth⟩ := ht'
      have h1 : g ∣ t - m := Nat.dvd_sub htg hm_props.1
      have h2 : h ∣ t - m := by
        have hb : h ∣ n - m := hm_props.2
        have hc : h ∣ n - t := hth
        have := Nat.dvd_sub hb hc
        rwa [show (n - m) - (n - t) = t - m by omega] at this
      exact Nat.lcm_dvd h1 h2
    have hinj : Set.InjOn (fun t => (t - m) / L) (↑S : Set ℕ) := by
      intro t1 ht1 t2 ht2 heq
      have h1 := hdvd t1 ht1
      have h2 := hdvd t2 ht2
      have e1 : (t1 - m) / L * L = t1 - m := Nat.div_mul_cancel h1
      have e2 : (t2 - m) / L * L = t2 - m := Nat.div_mul_cancel h2
      have heq' : (t1 - m) / L = (t2 - m) / L := heq
      have hle1 : m ≤ t1 := hm_le t1 ht1
      have hle2 : m ≤ t2 := hm_le t2 ht2
      have hsub : t1 - m = t2 - m := by
        calc t1 - m = (t1 - m) / L * L := e1.symm
          _ = (t2 - m) / L * L := by rw [heq']
          _ = t2 - m := e2
      omega
    calc S.card = (S.image (fun t => (t - m) / L)).card := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ (Finset.range ((n - 1) / L + 1)).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
            obtain ⟨t, ht, rfl⟩ := hx
            have ht' := ht
            simp only [hS, Finset.mem_filter, Finset.mem_Ico] at ht'
            obtain ⟨⟨h1, h2⟩, _⟩ := ht'
            have h3 : t - m ≤ n - 1 := by omega
            exact Nat.lt_succ_of_le (Nat.div_le_div_right h3)
        _ = (n - 1) / L + 1 := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

end GoldbachB13Crt
