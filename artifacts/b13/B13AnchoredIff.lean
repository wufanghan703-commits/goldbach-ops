import Mathlib
import Conjectures.Goldbach.B13AnchoredMean
import Conjectures.Goldbach.B13AnchoredEquiv

/-!
# 锚定均方位移与逐点目标的等价（在均值趋于 0 的前提下）
-/

namespace B13Anchored

open Finset

noncomputable def Saving (f : ℕ → ℂ) : Prop :=
  ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → (‖f n‖ / (n:ℝ))^2 ≤ δ

noncomputable def DfSmall (f : ℕ → ℂ) : Prop :=
  ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → Df f n n.sqrt ≤ δ

noncomputable def MeanSmall (f : ℕ → ℂ) : Prop :=
  ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → meanf f n n.sqrt ≤ δ

theorem saving_iff_Df (f : ℕ → ℂ) (hm : MeanSmall f) : Saving f ↔ DfSmall f := by
  constructor
  · intro h δ hδ
    have h36 : (0:ℝ) < δ / 36 := by linarith
    have h4 : (0:ℝ) < δ / 4 := by linarith
    obtain ⟨N1, hN1⟩ := h (δ / 4) h4
    obtain ⟨N2, hN2⟩ := hm (δ / 36) h36
    refine ⟨max N1 N2 + 1, fun n hn hne => ?_⟩
    have hn0 : 0 < n := by omega
    have hhn : n.sqrt ≤ n := Nat.sqrt_le_self n
    have hE : (‖f n‖ / (n:ℝ))^2 ≤ δ / 4 := hN1 n (by omega) hne
    have hM : meanf f n n.sqrt ≤ δ / 36 := hN2 n (by omega) hne
    have hD := Df_le f hn0 hhn
    linarith
  · intro hD δ hδ
    have h36 : (0:ℝ) < δ / 36 := by linarith
    obtain ⟨N, hN⟩ := hD (δ / 36) h36
    obtain ⟨N2, hN2⟩ := hm (δ / 36) h36
    refine ⟨max N N2 + 1, fun n hn hne => ?_⟩
    have hn0 : 0 < n := by omega
    have hhn : n.sqrt ≤ n := Nat.sqrt_le_self n
    have hDn : Df f n n.sqrt ≤ δ / 36 := hN n (by omega) hne
    have hM : meanf f n n.sqrt ≤ δ / 36 := hN2 n (by omega) hne
    have hE := energy_le f hn0 hhn
    linarith

end B13Anchored