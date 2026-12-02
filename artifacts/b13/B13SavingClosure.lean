import Mathlib

/-
Closure lemmas for the desk's `saving` predicate (same shape as
`B13MeanTransfer.saving`), Mathlib-only.
-/

namespace GoldbachB13Saving

/-- `saving f` : `‖f n‖ = o(n)` along even `n`. -/
def saving (f : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ T : ℕ, ∀ n : ℕ, T ≤ n → Even n → ‖f n‖ ≤ δ * (n : ℝ)

theorem saving_zero : saving (fun _ => 0) := by
  intro δ hδ
  exact ⟨0, fun n _ _ => by rw [norm_zero]; exact mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg n)⟩

theorem saving_neg {f : ℕ → ℂ} (hf : saving f) : saving (fun n => -f n) := by
  intro δ hδ
  obtain ⟨T, hT⟩ := hf δ hδ
  exact ⟨T, fun n hn he => by simpa [norm_neg] using hT n hn he⟩

theorem saving_add {f g : ℕ → ℂ} (hf : saving f) (hg : saving g) :
    saving (fun n => f n + g n) := by
  intro δ hδ
  have h2 : 0 < δ / 2 := by linarith
  obtain ⟨Tf, hTf⟩ := hf (δ / 2) h2
  obtain ⟨Tg, hTg⟩ := hg (δ / 2) h2
  refine ⟨max Tf Tg, fun n hn he => ?_⟩
  have h1 : Tf ≤ n := le_trans (le_max_left _ _) hn
  have h2' : Tg ≤ n := le_trans (le_max_right _ _) hn
  have hf' := hTf n h1 he
  have hg' := hTg n h2' he
  calc ‖f n + g n‖ ≤ ‖f n‖ + ‖g n‖ := norm_add_le _ _
    _ ≤ δ / 2 * (n : ℝ) + δ / 2 * (n : ℝ) := add_le_add hf' hg'
    _ = δ * (n : ℝ) := by ring

theorem saving_sub {f g : ℕ → ℂ} (hf : saving f) (hg : saving g) :
    saving (fun n => f n - g n) := by
  have := saving_add hf (saving_neg hg)
  simpa [sub_eq_add_neg] using this

theorem saving_smul {f : ℕ → ℂ} (c : ℝ) (hf : saving f) :
    saving (fun n => (c : ℂ) * f n) := by
  intro δ hδ
  rcases eq_or_ne c 0 with rfl | hc
  · simpa [zero_mul] using saving_zero δ hδ
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have hpos : 0 < δ / |c| := div_pos hδ hcpos
    obtain ⟨T, hT⟩ := hf (δ / |c|) hpos
    refine ⟨T, fun n hn he => ?_⟩
    have h1 := hT n hn he
    have hc' : ‖(c : ℂ)‖ = |c| := Complex.norm_real c
    have : ‖(c : ℂ) * f n‖ ≤ |c| * (δ / |c| * (n : ℝ)) := by
      rw [norm_mul, hc']
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt hcpos)
    calc ‖(c : ℂ) * f n‖ ≤ |c| * (δ / |c| * (n : ℝ)) := this
      _ = δ * (n : ℝ) := by
          rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hcpos)]

theorem saving_congr {f g : ℕ → ℂ} (hfg : ∀ᶠ n in Filter.atTop, f n = g n)
    (hf : saving f) : saving g := by
  intro δ hδ
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hfg
  obtain ⟨T, hT⟩ := hf δ hδ
  refine ⟨max T T0, fun n hn he => ?_⟩
  have h1 : T ≤ n := le_trans (le_max_left _ _) hn
  have h2 : T0 ≤ n := le_trans (le_max_right _ _) hn
  rw [← hT0 n h2]
  exact hT n h1 he

end GoldbachB13Saving