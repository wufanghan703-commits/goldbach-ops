import Conjectures.Goldbach.B13PointReductionAbstract
import Conjectures.Goldbach.B13ResidualShortWindowConcentration

/-
Instantiation of the B13 point-concentration reduction on the desk's own
accepted definitions (main, modules `B13ResidualShortWindowConcentration` and
`MixedB13ShortEvenMean`): the open point task for `frozenResidual` is
equivalent to the pointwise saving of the mixed-integral source
`B13EarlyTransfer.source`.
The two sibling mean statements are used exactly as on the desk:
`B13MeanTransfer.short_window` (mean at `√n` within `ε` of the mean at `n`)
and `B13MeanTransfer.dyadic` (the mean at `n` is `o(1)`), both fed with
`B13WindowDelivery.original_mean : inputBound source` and
`B13WindowDelivery.frozen_distance : distance source frozenResidual`.
-/

namespace B13PointTask

open Conjectures.Goldbach
open GoldbachB13Reduction

/-- The abstract `energy`/`mean` are the desk's own definitions. -/
lemma meanf_eq_desk (g : ℕ → ℂ) (n H : ℕ) :
    meanf g n H = B13MeanTransfer.mean g n H := rfl

lemma energyf_eq_desk (g : ℕ → ℂ) (n : ℕ) :
    energyf g n = B13MeanTransfer.energy g n := rfl

/-- The window mean of the frozen residual at the square-root window is
eventually small, by the two accepted sibling statements. -/
theorem windowMeanSmall_frozenResidual :
    WindowMeanSmall B13WindowDelivery.frozenResidual := by
  intro e he
  have hhalf : 0 < e / 2 := by linarith
  obtain ⟨N1, hN1⟩ := B13MeanTransfer.short_window
    B13WindowDelivery.original_mean B13WindowDelivery.frozen_distance (e / 2) hhalf
  obtain ⟨N2, hN2⟩ := B13MeanTransfer.dyadic
    B13WindowDelivery.original_mean B13WindowDelivery.frozen_distance (e / 2) hhalf
  refine ⟨max N1 N2, ?_⟩
  intro n hn hev
  have hA := hN1 n (le_trans (le_max_left N1 N2) hn) hev
  have hB := hN2 n (le_trans (le_max_right N1 N2) hn) hev
  show meanf B13WindowDelivery.frozenResidual n n.sqrt ≤ e
  rw [meanf_eq_desk]
  linarith

/-- `o(n)` for the frozen residual transfers to `o(n)` for the source. -/
theorem saving_of_saving_frozenResidual
    (hs : Saving B13WindowDelivery.frozenResidual) :
    B13MeanTransfer.saving B13EarlyTransfer.source := by
  intro d hd
  have hd2 : 0 < d / 2 := by linarith
  obtain ⟨T1, hT1⟩ := hs (d / 2) hd2
  obtain ⟨T2, hT2⟩ := B13WindowDelivery.frozen_distance (d / 2) hd2
  refine ⟨max T1 T2, ?_⟩
  intro n hn hev
  have h1 := hT1 n (le_trans (le_max_left T1 T2) hn) hev
  have h2 := hT2 n (le_trans (le_max_right T1 T2) hn) hev
  calc ‖B13EarlyTransfer.source n‖
      = ‖(B13EarlyTransfer.source n - B13WindowDelivery.frozenResidual n)
          + B13WindowDelivery.frozenResidual n‖ := by
        congr 1
        abel
    _ ≤ ‖B13EarlyTransfer.source n - B13WindowDelivery.frozenResidual n‖
          + ‖B13WindowDelivery.frozenResidual n‖ := norm_add_le _ _
    _ ≤ d / 2 * (n : ℝ) + d / 2 * (n : ℝ) := by linarith
    _ = d * (n : ℝ) := by ring

/-- Conversely, `o(n)` for the source transfers to `o(n)` for the residual
through the accepted distance statement. -/
theorem saving_frozenResidual_of_saving_source
    (hs : B13MeanTransfer.saving B13EarlyTransfer.source) :
    Saving B13WindowDelivery.frozenResidual := by
  intro d hd
  have hd2 : 0 < d / 2 := by linarith
  obtain ⟨T1, hT1⟩ := hs (d / 2) hd2
  obtain ⟨T2, hT2⟩ := B13WindowDelivery.frozen_distance (d / 2) hd2
  refine ⟨max T1 T2, ?_⟩
  intro n hn hev
  have h1 := hT1 n (le_trans (le_max_left T1 T2) hn) hev
  have h2 := hT2 n (le_trans (le_max_right T1 T2) hn) hev
  calc ‖B13WindowDelivery.frozenResidual n‖
      = ‖B13EarlyTransfer.source n
          - (B13EarlyTransfer.source n - B13WindowDelivery.frozenResidual n)‖ := by
        congr 1
        abel
    _ ≤ ‖B13EarlyTransfer.source n‖
          + ‖B13EarlyTransfer.source n - B13WindowDelivery.frozenResidual n‖ := norm_sub_le _ _
    _ ≤ d / 2 * (n : ℝ) + d / 2 * (n : ℝ) := by linarith
    _ = d * (n : ℝ) := by ring

/-- The frozen point-concentration task is equivalent to the pointwise saving
of the mixed-integral source. -/
theorem task_iff_saving_source :
    PointConc B13WindowDelivery.frozenResidual ↔
      B13MeanTransfer.saving B13EarlyTransfer.source := by
  constructor
  · intro hp
    exact saving_of_saving_frozenResidual
      (saving_of_pointConc hp windowMeanSmall_frozenResidual)
  · intro hs
    exact pointConc_of_saving (saving_frozenResidual_of_saving_source hs)

end B13PointTask
