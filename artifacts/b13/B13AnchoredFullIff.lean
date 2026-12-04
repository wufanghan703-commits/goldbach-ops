import Mathlib
import Conjectures.Goldbach.B13AnchoredIff
import Conjectures.Goldbach.B13AnchoredFinal
import Conjectures.Goldbach.B13TaskDisplacement

/-!
# 终局等价：冻结语句 ⟺ 锚定均方位移趋于 0
-/

namespace B13Anchored

open B13D

theorem MeanSmall_frozenResidual : MeanSmall B13WindowDelivery.frozenResidual := by
  intro δ hδ
  obtain ⟨N, hN⟩ := B13PointTask.windowMeanSmall_frozenResidual δ hδ
  exact ⟨N, fun n hn hne => by
    rw [meanf_bridge]
    exact hN n hn hne⟩

theorem statementTarget_iff_Df :
    B13Bridge.statementTarget ↔ DfSmall B13WindowDelivery.frozenResidual := by
  constructor
  · intro h
    have hss : B13MeanTransfer.saving B13EarlyTransfer.source :=
      B13Bridge.statementTarget_iff_saving_source.mp h
    have hsave : B13MeanTransfer.saving B13WindowDelivery.frozenResidual :=
      B13PointTask.saving_frozenResidual_of_saving_source hss
    have hs : Saving B13WindowDelivery.frozenResidual := by
      intro e he
      have he2 : (0:ℝ) < Real.sqrt e := Real.sqrt_pos.mpr he
      obtain ⟨N, hN⟩ := hsave (Real.sqrt e) he2
      refine ⟨max N 1, fun n hn hne => ?_⟩
      have hn0 : 0 < n := by omega
      have hb : ‖B13WindowDelivery.frozenResidual n‖ ≤ Real.sqrt e * (n:ℝ) := hN n (by omega) hne
      have hdiv : ‖B13WindowDelivery.frozenResidual n‖ / (n:ℝ) ≤ Real.sqrt e := by
        rw [div_le_iff₀ (by exact_mod_cast hn0)]
        linarith
      have h0 : (0:ℝ) ≤ ‖B13WindowDelivery.frozenResidual n‖ / (n:ℝ) := by positivity
      have hsq : (‖B13WindowDelivery.frozenResidual n‖ / (n:ℝ))^2 ≤ (Real.sqrt e)^2 :=
        pow_le_pow_left₀ h0 hdiv 2
      rwa [Real.sq_sqrt (le_of_lt he)] at hsq
    exact (saving_iff_Df B13WindowDelivery.frozenResidual MeanSmall_frozenResidual).mp hs
  · intro hD
    exact statementTarget_of_anchoredD hD

end B13Anchored