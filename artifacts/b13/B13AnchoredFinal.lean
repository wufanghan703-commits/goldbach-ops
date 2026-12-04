import Mathlib
import Conjectures.Goldbach.B13TopDefs
import Conjectures.Goldbach.B13AnchoredTarget
import Conjectures.Goldbach.B13StatementBridge
import Conjectures.Goldbach.B13TaskDisplacement

/-!
# b13 最终接口：锚定均方位移 ⇒ 冻结语句
-/

namespace B13Anchored

theorem meanf_bridge (f : ℕ → ℂ) (n H : ℕ) :
    B13Anchored.meanf f n H = B13MeanTransfer.mean f n H := by
  unfold B13Anchored.meanf B13MeanTransfer.mean B13MeanTransfer.energy
  congr 1
  rw [Nat.cast_add_one]

theorem meanf_bridge_red (f : ℕ → ℂ) (n H : ℕ) :
    GoldbachB13Reduction.meanf f n H = B13Anchored.meanf f n H := by
  unfold GoldbachB13Reduction.meanf GoldbachB13Reduction.energyf B13Anchored.meanf
  congr 1
  rw [Nat.cast_add_one]

theorem statementTarget_of_anchoredD
    (hD : ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n →
      B13Anchored.Df B13WindowDelivery.frozenResidual n n.sqrt ≤ δ) :
    B13Bridge.statementTarget := by
  have hmean : ∀ δ > 0, ∃ N, ∀ n ≥ N, Even n →
      B13Anchored.meanf B13WindowDelivery.frozenResidual n n.sqrt ≤ δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := B13PointTask.windowMeanSmall_frozenResidual δ hδ
    exact ⟨N, fun n hn hne => by
      rw [meanf_bridge]
      exact hN n hn hne⟩
  apply B13Bridge.statementTarget_iff_pointConc.mpr
  intro e he
  obtain ⟨N, hN⟩ := energy_small_of_anchoredD hD hmean he
  refine ⟨N, fun n hn hne => ?_⟩
  have h1 : (‖B13WindowDelivery.frozenResidual n‖ / (n : ℝ)) ^ 2 ≤
      B13Anchored.meanf B13WindowDelivery.frozenResidual n n.sqrt + e := hN n hn hne
  change (‖B13WindowDelivery.frozenResidual n‖ / (n : ℝ)) ^ 2 ≤
      GoldbachB13Reduction.meanf B13WindowDelivery.frozenResidual n n.sqrt + e
  rw [meanf_bridge_red]
  exact h1

end B13Anchored