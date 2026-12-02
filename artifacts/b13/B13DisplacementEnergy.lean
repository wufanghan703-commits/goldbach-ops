import Mathlib

/-!
# Energy-mean + displacement ⇒ pointwise saving (b13 interface)

Mtrya's reduction (`B13DisplacementReduction.saving_of_displacement`,
discussion #7344 / #7266), formalised over complex-valued sequences and the
desk's `mean`-of-energy definition:

if the `√n`-window mean of the energy `‖f m‖²/m²` is eventually `< ε` and the
window displacement `‖f n − f (n+2j)‖` is `≤ ε n` for all `j ≤ √n`, then
`‖f n‖ = o(n)`.

This is the only missing estimate in the b13 point-concentration task
(`docs/B13_DISCUSSION_INSIGHTS.md`).
-/

namespace GoldbachB13Energy

open Finset

/-- Energy of `f` at `n`: `(‖f n‖ / n)²`. -/
noncomputable def energyf (f : ℕ → ℂ) (n : ℕ) : ℝ := (‖f n‖ / (n : ℝ)) ^ 2

/-- Window mean of the energy over `n, n+2, …, n+2H`. -/
noncomputable def meanf (f : ℕ → ℂ) (n H : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (H + 1), energyf f (n + 2 * j)) / ((H : ℝ) + 1)

/-- Pointwise saving `‖f n‖ = o(n)`. -/
def Saving (f : ℕ → ℂ) : Prop :=
  ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n → ‖f n‖ ≤ δ * (n : ℝ)

/-- The `√n`-window energy mean of `f` is eventually small. -/
def EnergyMeanSmall (f : ℕ → ℂ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, Even n → meanf f n n.sqrt ≤ ε

/-- Uniform displacement bound on the `√n`-window. -/
def DisplacementSmall (f : ℕ → ℂ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, Even n → ∀ j : ℕ, j ≤ n.sqrt →
    ‖f (n + 2 * j) - f n‖ ≤ ε * (n : ℝ)

/-- **Displacement lemma.** A small energy mean plus a uniform displacement
bound implies pointwise saving. -/
theorem saving_of_energy_mean_of_displacement {f : ℕ → ℂ}
    (hmean : EnergyMeanSmall f) (hdisp : DisplacementSmall f) : Saving f := by
  intro δ hδ
  have h6 : (0 : ℝ) < δ / 6 := by linarith
  obtain ⟨N₁, h₁⟩ := hmean ((δ / 6) ^ 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hdisp (δ / 6) h6
  refine ⟨max N₁ N₂ + 3, ?_⟩
  intro n hn he
  have hn₁ : N₁ ≤ n := by omega
  have hn₂ : N₂ ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  set H : ℕ := n.sqrt with hH
  set a : ℝ := ‖f n‖ with ha
  set c : ℝ := δ / 6 with hc
  have hcpos : 0 < c := h6
  set x : ℝ := max 0 (a - c * (n : ℝ)) with hx
  have hx0 : 0 ≤ x := le_max_left 0 _
  have hxge : a - c * (n : ℝ) ≤ x := le_max_right 0 _
  have hHn : (H : ℝ) ≤ (n : ℝ) := by
    have h := Nat.sqrt_le_self n
    exact_mod_cast h
  -- each window energy is at least `(x/(3n))^2`
  have hterm : ∀ j ∈ Finset.range (H + 1),
      (x / (3 * (n : ℝ))) ^ 2 ≤ energyf f (n + 2 * j) := by
    intro j hj
    have hjH : j ≤ H := by
      have : j < H + 1 := Finset.mem_range.mp hj
      omega
    have hdisp' : ‖f (n + 2 * j) - f n‖ ≤ c * (n : ℝ) := by
      simpa [hc] using h₂ n hn₂ he j hjH
    have hnorm : a - c * (n : ℝ) ≤ ‖f (n + 2 * j)‖ := by
      have htri : ‖f n‖ ≤ ‖f n - f (n + 2 * j)‖ + ‖f (n + 2 * j)‖ := by
        have h := norm_add_le (f n - f (n + 2 * j)) (f (n + 2 * j))
        simpa [sub_add_cancel] using h
      have hsym : ‖f n - f (n + 2 * j)‖ = ‖f (n + 2 * j) - f n‖ := norm_sub_rev _ _
      have : a - c * (n : ℝ) ≤ ‖f (n + 2 * j)‖ := by
        rw [ha]
        linarith [hdisp', htri, hsym]
      exact this
    have hxnorm : x ≤ ‖f (n + 2 * j)‖ := by
      by_cases hneg : a - c * (n : ℝ) ≤ 0
      · have hx0' : x = 0 := by
          rw [hx]
          exact max_eq_left hneg
        rw [hx0']
        exact norm_nonneg _
      · have hpos : 0 < a - c * (n : ℝ) := not_le.mp hneg
        have hx' : x = a - c * (n : ℝ) := by
          rw [hx]
          exact max_eq_right (le_of_lt hpos)
        rw [hx']
        exact hnorm
    have hdenpos : (0 : ℝ) < (n + 2 * j : ℝ) := by positivity
    have hdenle : (n + 2 * j : ℝ) ≤ 3 * (n : ℝ) := by
      have hjR : (j : ℝ) ≤ (H : ℝ) := by exact_mod_cast hjH
      push_cast
      nlinarith
    have hstep1 : x / (3 * (n : ℝ)) ≤ ‖f (n + 2 * j)‖ / (3 * (n : ℝ)) := by
      gcongr
    have hstep2 : ‖f (n + 2 * j)‖ / (3 * (n : ℝ)) ≤ ‖f (n + 2 * j)‖ / (n + 2 * j : ℝ) := by
      gcongr
    calc (x / (3 * (n : ℝ))) ^ 2
        ≤ (‖f (n + 2 * j)‖ / (n + 2 * j : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hx0 (by positivity)) (le_trans hstep1 hstep2) 2
      _ = energyf f (n + 2 * j) := by
          rw [energyf]
          push_cast
          ring
  have hmean_le : meanf f n H ≤ c ^ 2 := by
    have h := h₁ n hn₁ he
    have hc' : c = δ / 6 := hc
    simpa [meanf, hH, hc'] using h
  have hlower : (x / (3 * (n : ℝ))) ^ 2 ≤ meanf f n H := by
    rw [meanf]
    have hsum : ((H : ℝ) + 1) * (x / (3 * (n : ℝ))) ^ 2 ≤
        ∑ j ∈ Finset.range (H + 1), energyf f (n + 2 * j) := by
      calc ((H : ℝ) + 1) * (x / (3 * (n : ℝ))) ^ 2
          = ∑ j ∈ Finset.range (H + 1), (x / (3 * (n : ℝ))) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ∑ j ∈ Finset.range (H + 1), energyf f (n + 2 * j) :=
            Finset.sum_le_sum hterm
    have hden : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hden]
    linarith
  have hx2 : x ^ 2 ≤ (3 * (n : ℝ)) ^ 2 * c ^ 2 := by
    have hle : (x / (3 * (n : ℝ))) ^ 2 ≤ c ^ 2 := le_trans hlower hmean_le
    have h3n : (0 : ℝ) < 3 * (n : ℝ) := by positivity
    have h := mul_le_mul_of_nonneg_right hle (sq_nonneg (3 * (n : ℝ)))
    have hxeq : (x / (3 * (n : ℝ))) ^ 2 * (3 * (n : ℝ)) ^ 2 = x ^ 2 := by
      field_simp
    nlinarith [hxeq]
  have hxle : x ≤ 3 * (n : ℝ) * c := by
    have hc0 : 0 ≤ c := le_of_lt hcpos
    nlinarith [hx2, hx0, mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ)) hc0]
  have ha_le : a ≤ x + c * (n : ℝ) := by linarith [hxge]
  have hfinal : a ≤ δ * (n : ℝ) := by
    have hxle' : x ≤ δ / 2 * (n : ℝ) := by
      calc x ≤ 3 * (n : ℝ) * c := hxle
        _ = δ / 2 * (n : ℝ) := by rw [hc]; ring
    have hcn : c * (n : ℝ) = δ / 6 * (n : ℝ) := by rw [hc]
    have : a ≤ δ / 2 * (n : ℝ) + δ / 6 * (n : ℝ) := by linarith
    have heq : δ / 2 * (n : ℝ) + δ / 6 * (n : ℝ) = 2 / 3 * δ * (n : ℝ) := by ring
    have hδn : 2 / 3 * δ * (n : ℝ) ≤ δ * (n : ℝ) := by
      have hpos : 0 ≤ δ * (n : ℝ) := mul_nonneg (le_of_lt hδ) (le_of_lt hnpos)
      nlinarith
    linarith
  simpa [ha] using hfinal

end GoldbachB13Energy
