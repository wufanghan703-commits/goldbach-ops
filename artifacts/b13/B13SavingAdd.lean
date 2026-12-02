import Conjectures.Goldbach.B13PointReductionAbstract

/-!
# Additivity of the pointwise saving predicate

`Saving g` (`‖g n‖ = o(n)` along even `n`) is closed under sums.  This is the
elementary step that lets the frozen residual be assembled from savings of its
four parts (`farCount`, `insideHigh`, `outsideLow`, `outsideHigh`).
-/

namespace GoldbachB13Reduction

/-- `Saving` is closed under addition. -/
theorem saving_add {f g : ℕ → ℂ} (hf : Saving f) (hg : Saving g) : Saving (f + g) := by
  intro e he
  have h2 : 0 < e / 2 := by linarith
  obtain ⟨Nf, hNf⟩ := hf (e / 2) h2
  obtain ⟨Ng, hNg⟩ := hg (e / 2) h2
  refine ⟨max Nf Ng, fun n hn hEven => ?_⟩
  have hnf := hNf n (le_trans (le_max_left _ _) hn) hEven
  have hng := hNg n (le_trans (le_max_right _ _) hn) hEven
  calc ‖(f + g) n‖ = ‖f n + g n‖ := rfl
    _ ≤ ‖f n‖ + ‖g n‖ := norm_add_le _ _
    _ ≤ e / 2 * (n : ℝ) + e / 2 * (n : ℝ) := add_le_add hnf hng
    _ = e * (n : ℝ) := by ring

/-- `Saving` is closed under negation. -/
theorem saving_neg {f : ℕ → ℂ} (hf : Saving f) : Saving (-f) := by
  intro e he
  obtain ⟨N, hN⟩ := hf e he
  refine ⟨N, fun n hn hEven => ?_⟩
  have := hN n hn hEven
  simpa [norm_neg] using this

/-- `Saving` of a sum of four parts, assembled pairwise. -/
theorem saving_sum4 {a b c d : ℕ → ℂ}
    (ha : Saving a) (hb : Saving b) (hc : Saving c) (hd : Saving d) :
    Saving ((a + b) + (c + d)) :=
  saving_add (saving_add ha hb) (saving_add hc hd)

end GoldbachB13Reduction
