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
