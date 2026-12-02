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
