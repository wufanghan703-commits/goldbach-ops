import Mathlib
import Conjectures.Goldbach.B13AnchoredFromUniform
import Conjectures.Goldbach.B13AnchoredFinal

/-!
# b13 conditional submission kit

Four *part-displacement* obligations (one per frozen part) imply
`DisplacementSmall frozenResidual`, hence (via the verified chain)
`B13Bridge.statementTarget`.

This isolates exactly the analytic input: the cross-row trilinear
Kloosterman estimate is what must establish the four `PartDisplacement`s.
-/

namespace B13Kit

open B13WindowDelivery

noncomputable section

/-- Uniform-in-`j` displacement bound for a single frozen part. -/
def PartDisplacement (f : ℕ → ℂ) : Prop :=
  ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → ∀ j, j ≤ n.sqrt → ‖f (n + 2 * j) - f n‖ ≤ δ * (n : ℝ)

/-- The four analysis obligations. -/
structure KitHyp where
  far : PartDisplacement B13WindowDelivery.frozenParts.1
  innerHigh : PartDisplacement B13WindowDelivery.frozenParts.2.1
  outsideLow : PartDisplacement B13WindowDelivery.frozenParts.2.2.1
  outsideHigh : PartDisplacement B13WindowDelivery.frozenParts.2.2.2

theorem displacementSmall_of_kit (h : KitHyp) :
    GoldbachB13Energy.DisplacementSmall B13WindowDelivery.frozenResidual := by
  intro δ hδ
  have h4 : 0 < δ / 4 := by linarith
  obtain ⟨N1, hN1⟩ := h.far (δ / 4) h4
  obtain ⟨N2, hN2⟩ := h.innerHigh (δ / 4) h4
  obtain ⟨N3, hN3⟩ := h.outsideLow (δ / 4) h4
  obtain ⟨N4, hN4⟩ := h.outsideHigh (δ / 4) h4
  refine ⟨max N1 (max N2 (max N3 N4)), ?_⟩
  intro n hn he j hj
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn3 : N3 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn4 : N4 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have b1 := hN1 n hn1 he j hj
  have b2 := hN2 n hn2 he j hj
  have b3 := hN3 n hn3 he j hj
  have b4 := hN4 n hn4 he j hj
  set a : ℂ := B13WindowDelivery.frozenParts.1 (n + 2 * j) - B13WindowDelivery.frozenParts.1 n
  set b : ℂ := B13WindowDelivery.frozenParts.2.1 (n + 2 * j) - B13WindowDelivery.frozenParts.2.1 n
  set c : ℂ := B13WindowDelivery.frozenParts.2.2.1 (n + 2 * j) - B13WindowDelivery.frozenParts.2.2.1 n
  set d : ℂ := B13WindowDelivery.frozenParts.2.2.2 (n + 2 * j) - B13WindowDelivery.frozenParts.2.2.2 n
  have ha : ‖a‖ ≤ δ / 4 * (n : ℝ) := b1
  have hb : ‖b‖ ≤ δ / 4 * (n : ℝ) := b2
  have hc : ‖c‖ ≤ δ / 4 * (n : ℝ) := b3
  have hd : ‖d‖ ≤ δ / 4 * (n : ℝ) := b4
  have hunfold :
      B13WindowDelivery.frozenResidual (n + 2 * j) - B13WindowDelivery.frozenResidual n
        = (a + b) + (c + d) := by
    unfold B13WindowDelivery.frozenResidual
    ring
  rw [hunfold]
  have h1 : ‖(a + b) + (c + d)‖ ≤ ‖a + b‖ + ‖c + d‖ := norm_add_le _ _
  have h2 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  have h3 : ‖c + d‖ ≤ ‖c‖ + ‖d‖ := norm_add_le _ _
  linarith

end

end B13Kit
