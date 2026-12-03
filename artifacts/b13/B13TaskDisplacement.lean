import Conjectures.Goldbach.B13StatementBridge
import Conjectures.Goldbach.B13PointTaskReal
import Conjectures.Goldbach.B13SavingClosure
import Conjectures.Goldbach.B13DisplacementEnergy

/-!
# b13 point task: final conditional assembly

`statementTarget` follows from the two explicit estimates
`EnergyMeanSmall frozenResidual` and `DisplacementSmall frozenResidual`.
-/

open Filter

namespace B13TaskDisplacement

theorem saving_source_of_saving_frozenResidual
    (h : B13MeanTransfer.saving B13WindowDelivery.frozenResidual) :
    B13MeanTransfer.saving B13EarlyTransfer.source := by
  have hd : B13MeanTransfer.saving
      (fun n => B13EarlyTransfer.source n - B13WindowDelivery.frozenResidual n) :=
    B13WindowDelivery.frozen_distance
  have hsum : B13MeanTransfer.saving
      (fun n => B13WindowDelivery.frozenResidual n +
        (B13EarlyTransfer.source n - B13WindowDelivery.frozenResidual n)) :=
    GoldbachB13Saving.saving_add h hd
  intro e he
  obtain ⟨N, hN⟩ := hsum e he
  exact ⟨N, fun n hn hev => by
    have := hN n hn hev
    simpa [add_sub_cancel] using this⟩

theorem statementTarget_of_displacement
    (hmean : GoldbachB13Energy.EnergyMeanSmall B13WindowDelivery.frozenResidual)
    (hdisp : GoldbachB13Energy.DisplacementSmall B13WindowDelivery.frozenResidual) :
    B13Bridge.statementTarget :=
  B13Bridge.statementTarget_of_saving_source
    (saving_source_of_saving_frozenResidual
      (GoldbachB13Energy.saving_of_energy_mean_of_displacement hmean hdisp))

end B13TaskDisplacement

lemma energy_mean_eq_desk (n H : ℕ) :
    GoldbachB13Energy.meanf B13WindowDelivery.frozenResidual n H =
      B13MeanTransfer.mean B13WindowDelivery.frozenResidual n H := by
  unfold GoldbachB13Energy.meanf GoldbachB13Energy.energyf B13MeanTransfer.mean B13MeanTransfer.energy
  push_cast
  rfl

/-- The window mean of the frozen residual is small, using the two accepted
mean theorems of the desk (short_window and dyadic). -/
theorem energyMeanSmall_frozenResidual :
    GoldbachB13Energy.EnergyMeanSmall B13WindowDelivery.frozenResidual := by
  intro e he
  have hh : (0:ℝ) < e / 2 := half_pos he
  obtain ⟨N1, hN1⟩ :=
    B13MeanTransfer.short_window B13WindowDelivery.original_mean B13WindowDelivery.frozen_distance (e / 2) hh
  obtain ⟨N2, hN2⟩ :=
    B13MeanTransfer.dyadic B13WindowDelivery.original_mean B13WindowDelivery.frozen_distance (e / 2) hh
  refine ⟨max N1 N2, ?_⟩
  intro n hn hEven
  rw [energy_mean_eq_desk]
  have h1 := hN1 n (le_trans (le_max_left _ _) hn) hEven
  have h2 := hN2 n (le_trans (le_max_right _ _) hn) hEven
  linarith [h1, h2]

/-- Final conditional form: a single remaining estimate (the displacement of
the frozen residual) implies the whole desk target. -/
theorem statementTarget_of_displacement_only
    (hdisp : GoldbachB13Energy.DisplacementSmall B13WindowDelivery.frozenResidual) :
    B13Bridge.statementTarget :=
  B13TaskDisplacement.statementTarget_of_displacement energyMeanSmall_frozenResidual hdisp


/-! ## The reverse direction: the target implies the displacement bound -/

lemma meanf_eq_reduction (f : ℕ → ℂ) (n H : ℕ) :
    GoldbachB13Energy.meanf f n H = GoldbachB13Reduction.meanf f n H := by
  unfold GoldbachB13Energy.meanf GoldbachB13Reduction.meanf
  congr 1
  push_cast
  ring

lemma windowMeanSmall_frozenResidual :
    GoldbachB13Reduction.WindowMeanSmall B13WindowDelivery.frozenResidual := by
  intro e he
  obtain ⟨N, hN⟩ := energyMeanSmall_frozenResidual e he
  exact ⟨N, fun n hn hev => by
    rw [← meanf_eq_reduction]
    exact hN n hn hev⟩

lemma saving_frozenResidual_of_statementTarget (h : B13Bridge.statementTarget) :
    B13MeanTransfer.saving B13WindowDelivery.frozenResidual := by
  have hp : GoldbachB13Reduction.PointConc B13WindowDelivery.frozenResidual :=
    (B13Bridge.statementTarget_iff_pointConc).mp h
  have hs : GoldbachB13Reduction.Saving B13WindowDelivery.frozenResidual :=
    GoldbachB13Reduction.saving_of_pointConc hp windowMeanSmall_frozenResidual
  intro e he
  exact hs e he

/-- Saving implies the uniform window displacement bound (triangle inequality). -/
theorem displacementSmall_of_saving {f : ℕ → ℂ} (h : GoldbachB13Energy.Saving f) :
    GoldbachB13Energy.DisplacementSmall f := by
  intro e he
  have h4 : (0 : ℝ) < e / 8 := by linarith
  obtain ⟨N, hN⟩ := h (e / 8) h4
  refine ⟨max N 4, ?_⟩
  intro n hn hev j hj
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have h1 : ‖f n‖ ≤ (e / 8) * (n : ℝ) := hN n hNn hev
  have hEven : Even (n + 2 * j) := Even.add hev (even_two_mul j)
  have hNn' : N ≤ n + 2 * j := le_trans hNn (Nat.le_add_right n (2 * j))
  have h2 : ‖f (n + 2 * j)‖ ≤ (e / 8) * ((n + 2 * j : ℕ) : ℝ) := hN (n + 2 * j) hNn' hEven
  have hsq : j * j ≤ n := (Nat.le_sqrt).mp hj
  have hj2 : 2 * j ≤ n := by
    rcases Nat.lt_or_ge j 2 with hlt | hge
    · omega
    · have hmul : 2 * j ≤ j * j := Nat.mul_le_mul_right j hge
      exact le_trans hmul hsq
  have hcast : ((n + 2 * j : ℕ) : ℝ) = (n : ℝ) + 2 * (j : ℝ) := by push_cast; ring
  have hj2R : (2 * j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj2
  have h2' : ‖f (n + 2 * j)‖ ≤ (e / 8) * (2 * (n : ℝ)) := by
    have hle : ((n + 2 * j : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      rw [hcast]; linarith
    exact le_trans h2 (mul_le_mul_of_nonneg_left hle h4.le)
  calc ‖f (n + 2 * j) - f n‖ ≤ ‖f (n + 2 * j)‖ + ‖f n‖ := norm_sub_le _ _
    _ ≤ (e / 8) * (2 * (n : ℝ)) + (e / 8) * (n : ℝ) := by linarith
    _ = (3 / 8) * (e * (n : ℝ)) := by ring
    _ ≤ e * (n : ℝ) := by nlinarith [mul_nonneg he.le (Nat.cast_nonneg n)]

/-- **Two-sided form.** The frozen desk target is *equivalent* to the single
displacement estimate: neither direction loses anything. -/
theorem statementTarget_iff_displacement :
    B13Bridge.statementTarget ↔ GoldbachB13Energy.DisplacementSmall B13WindowDelivery.frozenResidual :=
  ⟨fun h => displacementSmall_of_saving (saving_frozenResidual_of_statementTarget h),
   fun h => statementTarget_of_displacement_only h⟩
