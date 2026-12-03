import Conjectures.Goldbach.B13TaskDisplacement
import Conjectures.Goldbach.B13DisplacementTransfer

/-!
# b13: the black-box interface for the remaining analytic input

The whole desk task has been reduced (both directions) to a single estimate:
the uniform displacement of the frozen residual, equivalently of the analytic
source integral.  This file isolates that estimate as an explicit hypothesis so
that any future analytic input can be plugged in without repeating the
reduction:

* `statementTarget_of_part_displacements` — it suffices to bound the window
  displacement of each of the four frozen parts separately;
* `statementTarget_of_kloostermanInput` — it suffices to bound the source;
* `statementTarget_of_power_saving` — it suffices to have a power saving
  `C n^{1-δ}` with `δ > 0` for the source displacement (the shape in which the
  DFI/Kloosterman literature states its bounds).
-/

namespace B13BlackBox

open GoldbachB13Energy

/-- First frozen part: the far count (main's `innerLowFarLongLeftBulk`). -/
noncomputable def part1 : ℕ → ℂ := B13WindowDelivery.frozenParts.1

/-- Second frozen part (main's `symmetricHighInterior`). -/
noncomputable def part2 : ℕ → ℂ := B13WindowDelivery.frozenParts.2.1

/-- Third frozen part (main's `lowExteriorWithLeftHalfRemoved`). -/
noncomputable def part3 : ℕ → ℂ := B13WindowDelivery.frozenParts.2.2.1

/-- Fourth frozen part (main's `highExteriorCentered`). -/
noncomputable def part4 : ℕ → ℂ := B13WindowDelivery.frozenParts.2.2.2

lemma frozenResidual_eq :
    B13WindowDelivery.frozenResidual
      = fun n => (part1 n + part2 n) + (part3 n + part4 n) := rfl

/-- Sums of sequences with small displacement again have small displacement. -/
theorem displacementSmall_add {f g : ℕ → ℂ}
    (hf : DisplacementSmall f) (hg : DisplacementSmall g) :
    DisplacementSmall (fun n => f n + g n) := by
  intro e he
  have h2 : (0 : ℝ) < e / 2 := by linarith
  obtain ⟨Nf, hNf⟩ := hf (e / 2) h2
  obtain ⟨Ng, hNg⟩ := hg (e / 2) h2
  refine ⟨max Nf Ng, ?_⟩
  intro n hn hev j hj
  have hf' : Nf ≤ n := le_trans (le_max_left _ _) hn
  have hg' : Ng ≤ n := le_trans (le_max_right _ _) hn
  have h1 : ‖f (n + 2 * j) - f n‖ ≤ (e / 2) * (n : ℝ) := hNf n hf' hev j hj
  have h2' : ‖g (n + 2 * j) - g n‖ ≤ (e / 2) * (n : ℝ) := hNg n hg' hev j hj
  have hdecomp : (f (n + 2 * j) + g (n + 2 * j)) - (f n + g n)
      = (f (n + 2 * j) - f n) + (g (n + 2 * j) - g n) := by ring
  rw [hdecomp]
  calc ‖(f (n + 2 * j) - f n) + (g (n + 2 * j) - g n)‖
      ≤ ‖f (n + 2 * j) - f n‖ + ‖g (n + 2 * j) - g n‖ := norm_add_le _ _
    _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := by linarith
    _ = e * (n : ℝ) := by ring

/-- It is enough to control the four frozen parts separately. -/
theorem displacementSmall_frozen_of_parts
    (h1 : DisplacementSmall part1) (h2 : DisplacementSmall part2)
    (h3 : DisplacementSmall part3) (h4 : DisplacementSmall part4) :
    DisplacementSmall B13WindowDelivery.frozenResidual := by
  have h12 : DisplacementSmall (fun n => part1 n + part2 n) :=
    displacementSmall_add h1 h2
  have h34 : DisplacementSmall (fun n => part3 n + part4 n) :=
    displacementSmall_add h3 h4
  have hsum : DisplacementSmall (fun n => (part1 n + part2 n) + (part3 n + part4 n)) :=
    displacementSmall_add h12 h34
  simpa only [frozenResidual_eq] using hsum

/-- The isolated analytic input: the source integral has `o(n)` window
displacement (this is the DFI/Kloosterman-type estimate). -/
def KloostermanInput : Prop := DisplacementSmall B13EarlyTransfer.source

/-- Main interface: the analytic input implies the whole desk target. -/
theorem statementTarget_of_kloostermanInput (h : KloostermanInput) :
    B13Bridge.statementTarget := by
  have hfr : DisplacementSmall B13WindowDelivery.frozenResidual :=
    (B13DisplacementTransfer.displacementSmall_iff_source).mpr h
  exact (statementTarget_iff_displacement).mpr hfr

/-- It is enough to control the four frozen parts separately. -/
theorem statementTarget_of_part_displacements
    (h1 : DisplacementSmall part1) (h2 : DisplacementSmall part2)
    (h3 : DisplacementSmall part3) (h4 : DisplacementSmall part4) :
    B13Bridge.statementTarget :=
  (statementTarget_iff_displacement).mpr (displacementSmall_frozen_of_parts h1 h2 h3 h4)

/-- Power-saving form: a bound `C n^{1-δ}` with `δ > 0` for the source
displacement (the shape of the published Kloosterman bounds) suffices. -/
theorem statementTarget_of_power_saving {δ C : ℝ} (hδ : 0 < δ)
    (h : ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, j ≤ n.sqrt →
      ‖B13EarlyTransfer.source (n + 2 * j) - B13EarlyTransfer.source n‖
        ≤ C * (n : ℝ) ^ (1 - δ)) :
    B13Bridge.statementTarget := by
  apply statementTarget_of_kloostermanInput
  intro e he
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
    have hr : Filter.Tendsto (fun x : ℝ => x ^ (-δ)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hδ
    exact hr.comp tendsto_natCast_atTop_atTop
  have ht2 : Filter.Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-δ)) Filter.atTop (nhds 0) := by
    simpa using ht.const_mul C
  have hev : ∀ᶠ n : ℕ in Filter.atTop, C * (n : ℝ) ^ (-δ) ≤ e := by
    have hlt := (tendsto_order.1 ht2).2 e he
    exact hlt.mono (fun n hn => le_of_lt hn)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨N, hN⟩ := h
  refine ⟨max N (max N2 1), ?_⟩
  intro n hn hev2 j hj
  have hN' : N ≤ n := le_trans (le_max_left _ _) hn
  have hN2' : N2 ≤ n :=
    le_trans (le_max_left N2 1) (le_trans (le_max_right N _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right N2 1) (le_trans (le_max_right N _) hn)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hbound := hN n hN' hev2 j hj
  have hevent := hN2 n hN2'
  calc ‖B13EarlyTransfer.source (n + 2 * j) - B13EarlyTransfer.source n‖
      ≤ C * (n : ℝ) ^ (1 - δ) := hbound
    _ = (C * (n : ℝ) ^ (-δ)) * (n : ℝ) := by
        rw [show (1 : ℝ) - δ = -δ + 1 by ring, Real.rpow_add hnpos, Real.rpow_one]
        ring
    _ ≤ e * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hevent (le_of_lt hnpos)

/-- The zero sequence has small displacement. -/
theorem displacementSmall_zero : DisplacementSmall (fun _ => (0 : ℂ)) := by
  intro e he
  exact ⟨0, fun n hn hev j hj => by
    simpa using mul_nonneg (le_of_lt he) (Nat.cast_nonneg n)⟩

/-- Negation preserves small displacement. -/
theorem displacementSmall_neg {f : ℕ → ℂ} (hf : DisplacementSmall f) :
    DisplacementSmall (fun n => -f n) := by
  intro e he
  obtain ⟨N, hN⟩ := hf e he
  refine ⟨N, fun n hn hev j hj => ?_⟩
  have h := hN n hn hev j hj
  have hdecomp : -f (n + 2 * j) - -f n = -(f (n + 2 * j) - f n) := by ring
  rw [hdecomp, norm_neg]
  exact h

/-- Scalar multiples preserve small displacement. -/
theorem displacementSmall_const_mul (c : ℂ) {f : ℕ → ℂ}
    (hf : DisplacementSmall f) : DisplacementSmall (fun n => c * f n) := by
  intro e he
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    exact ⟨0, fun n hn hev j hj => by
      simpa using mul_nonneg (le_of_lt he) (Nat.cast_nonneg n)⟩
  · have hcpos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc
    have h2 : (0 : ℝ) < e / ‖c‖ := div_pos he hcpos
    obtain ⟨N, hN⟩ := hf (e / ‖c‖) h2
    refine ⟨N, fun n hn hev j hj => ?_⟩
    have h := hN n hn hev j hj
    have hdecomp : c * f (n + 2 * j) - c * f n = c * (f (n + 2 * j) - f n) := by ring
    rw [hdecomp, norm_mul]
    calc ‖c‖ * ‖f (n + 2 * j) - f n‖ ≤ ‖c‖ * ((e / ‖c‖) * (n : ℝ)) := by
          exact mul_le_mul_of_nonneg_left h (le_of_lt hcpos)
      _ = e * (n : ℝ) := by
          field_simp [hcpos.ne']


/-- Power-saving form with a logarithmic loss (the shape in which published
Kloosterman bounds are usually stated): a bound `C n^{1-δ} (log n)^k` with
`δ > 0`, `k ≥ 1` suffices. -/
theorem statementTarget_of_power_saving_log {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {k : ℕ} (hk : 0 < k)
    (h : ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, j ≤ n.sqrt →
      ‖B13EarlyTransfer.source (n + 2 * j) - B13EarlyTransfer.source n‖
        ≤ C * (n : ℝ) ^ (1 - δ) * (Real.log (n : ℝ)) ^ k) :
    B13Bridge.statementTarget := by
  apply statementTarget_of_kloostermanInput
  intro e he
  have hδ2 : (0 : ℝ) < δ / 2 := by positivity
  have hlog : Asymptotics.IsLittleO Filter.atTop (fun x : ℝ => Real.log x)
      (fun x : ℝ => x ^ (δ / (2 * (k : ℝ)))) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hpow : Asymptotics.IsLittleO Filter.atTop (fun x : ℝ => (Real.log x) ^ k)
      (fun x : ℝ => (x ^ (δ / (2 * (k : ℝ)))) ^ k) := hlog.pow hk
  have hEq : ∀ x : ℝ, 0 ≤ x → ((x) ^ (δ / (2 * (k : ℝ)))) ^ k = x ^ (δ / 2) := by
    intro x hx
    rw [← Real.rpow_natCast (x ^ (δ / (2 * (k : ℝ)))) k]
    rw [← Real.rpow_mul hx]
    congr 1
    field_simp
  have hcomp : Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (Real.log (n : ℝ)) ^ k)
      (fun n : ℕ => (n : ℝ) ^ (δ / 2)) :=
    (hpow.comp_tendsto tendsto_natCast_atTop_atTop).congr (fun _ => rfl)
      (fun n => hEq (n : ℝ) (Nat.cast_nonneg n))
  have hPev : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ)) ^ k ≤ (n : ℝ) ^ (δ / 2) := by
    filter_upwards [hcomp.bound (by norm_num : (0 : ℝ) < 1),
      Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlog1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hpk : 0 ≤ (Real.log (n : ℝ)) ^ k := pow_nonneg hlog1 k
    have hrp : 0 ≤ (n : ℝ) ^ (δ / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    simpa [Real.norm_eq_abs, abs_of_nonneg hlog1, abs_of_nonneg hpk, abs_of_nonneg hrp] using hn
  have hQev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(δ / 2)) ≤ e / C := by
    have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(δ / 2))) Filter.atTop (nhds 0) := by
      have hr : Filter.Tendsto (fun x : ℝ => x ^ (-(δ / 2))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop hδ2
      exact hr.comp tendsto_natCast_atTop_atTop
    have hlt := (tendsto_order.1 htend).2 (e / C) (div_pos he hC)
    exact hlt.mono (fun n hn => le_of_lt hn)
  obtain ⟨NP, hNP⟩ := Filter.eventually_atTop.1 hPev
  obtain ⟨NQ, hNQ⟩ := Filter.eventually_atTop.1 hQev
  obtain ⟨N, hN⟩ := h
  refine ⟨max N (max NP (max NQ 1)), ?_⟩
  intro n hn hev2 j hj
  have hN' : N ≤ n := le_trans (le_max_left _ _) hn
  have hNP' : NP ≤ n :=
    le_trans (le_max_left NP (max NQ 1)) (le_trans (le_max_right N _) hn)
  have hNQ' : NQ ≤ n :=
    le_trans (le_max_left NQ 1) (le_trans (le_max_right NP _) (le_trans (le_max_right N _) hn))
  have hn1 : 1 ≤ n :=
    le_trans (le_max_right NQ 1) (le_trans (le_max_right NP _) (le_trans (le_max_right N _) hn))
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlog1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hpk : 0 ≤ (Real.log (n : ℝ)) ^ k := pow_nonneg hlog1 k
  have hP := hNP n hNP'
  have hQ := hNQ n hNQ'
  have hprod : (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ) ≤ e / C := by
    have hfac : (n : ℝ) ^ (-δ) = (n : ℝ) ^ (-(δ / 2)) * (n : ℝ) ^ (-(δ / 2)) := by
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    have h3 : (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(δ / 2)) ≤ 1 := by
      have hmul : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(δ / 2)) = 1 := by
        rw [← Real.rpow_add hnpos]
        simp
      calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(δ / 2))
          ≤ (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(δ / 2)) :=
            mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        _ = 1 := hmul
    calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ)
        = ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(δ / 2))) * (n : ℝ) ^ (-(δ / 2)) := by
          rw [hfac]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(δ / 2)) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      _ ≤ e / C := by
          simpa using hQ
  have hb := hN n hN' hev2 j hj
  have hfac1 : (n : ℝ) ^ (1 - δ) = (n : ℝ) * (n : ℝ) ^ (-δ) := by
    rw [show (1 : ℝ) - δ = 1 + (-δ) by ring, Real.rpow_add hnpos, Real.rpow_one]
  calc ‖B13EarlyTransfer.source (n + 2 * j) - B13EarlyTransfer.source n‖
      ≤ C * (n : ℝ) ^ (1 - δ) * (Real.log (n : ℝ)) ^ k := hb
    _ = C * ((n : ℝ) * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-δ))) := by
        rw [hfac1]; ring
    _ ≤ C * ((n : ℝ) * (e / C)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
        exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n)
    _ = e * (n : ℝ) := by
        field_simp [hC.ne']

end B13BlackBox
