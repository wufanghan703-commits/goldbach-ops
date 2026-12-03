import Conjectures.Goldbach.B13StatementBridge
import Conjectures.Goldbach.B13PointTaskReal
import Conjectures.Goldbach.B13SavingClosure
import Conjectures.Goldbach.B13DisplacementEnergy

/-!
# b13: transferring the displacement estimate to the analytic source

`B13WindowDelivery.frozen_distance` states that `B13EarlyTransfer.source` and
`B13WindowDelivery.frozenResidual` differ by a saving (`o(n)`) sequence.  Hence
the displacement bound of one is equivalent to the displacement bound of the
other: the arithmetic target and the analytic object `source` (the mixed
integral of the discussion, cf. `DeepArcKernel`) carry exactly the same
remaining estimate.
-/

namespace B13DisplacementTransfer

open GoldbachB13Energy

/-- If two sequences differ by a saving sequence, the displacement bounds are
interchangeable. -/
theorem displacementSmall_of_distance {f g : ℕ → ℂ}
    (hg : DisplacementSmall g)
    (hd : B13MeanTransfer.saving (fun n => f n - g n)) :
    DisplacementSmall f := by
  intro e he
  have h4 : (0 : ℝ) < e / 4 := by linarith
  obtain ⟨Ng, hNg⟩ := hg (e / 4) h4
  obtain ⟨Nh, hNh⟩ := hd (e / 4) h4
  refine ⟨max Ng (max Nh 4), ?_⟩
  intro n hn hev j hj
  have hNg' : Ng ≤ n :=
    le_trans (le_max_left Ng (max Nh 4)) hn
  have hNh' : Nh ≤ n :=
    le_trans (le_max_left Nh 4) (le_trans (le_max_right Ng (max Nh 4)) hn)
  have hn4 : 4 ≤ n :=
    le_trans (le_max_right Nh 4) (le_trans (le_max_right Ng (max Nh 4)) hn)
  have hEven : Even (n + 2 * j) := Even.add hev (even_two_mul j)
  have hNg2 : Ng ≤ n + 2 * j := le_trans hNg' (Nat.le_add_right n (2 * j))
  have hNh2 : Nh ≤ n + 2 * j := le_trans hNh' (Nat.le_add_right n (2 * j))
  have hgs : ‖g (n + 2 * j) - g n‖ ≤ (e / 4) * (n : ℝ) := hNg n hNg' hev j hj
  have hhm : ‖f (n + 2 * j) - g (n + 2 * j)‖ ≤ (e / 4) * ((n + 2 * j : ℕ) : ℝ) :=
    hNh (n + 2 * j) hNh2 hEven
  have hhn : ‖f n - g n‖ ≤ (e / 4) * (n : ℝ) := hNh n hNh' hev
  have hsq : j * j ≤ n := (Nat.le_sqrt).mp hj
  have hj2 : 2 * j ≤ n := by
    rcases Nat.lt_or_ge j 2 with hlt | hge
    · omega
    · have hmul : 2 * j ≤ j * j := Nat.mul_le_mul_right j hge
      exact le_trans hmul hsq
  have hcast : ((n + 2 * j : ℕ) : ℝ) = (n : ℝ) + 2 * (j : ℝ) := by push_cast; ring
  have hj2R : (2 * j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj2
  have hm : ((n + 2 * j : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    rw [hcast]; linarith
  have hhm' : ‖f (n + 2 * j) - g (n + 2 * j)‖ ≤ (e / 4) * (2 * (n : ℝ)) :=
    le_trans hhm (mul_le_mul_of_nonneg_left hm h4.le)
  have hdecomp : f (n + 2 * j) - f n
      = (g (n + 2 * j) - g n) + ((f (n + 2 * j) - g (n + 2 * j)) - (f n - g n)) := by
    ring
  rw [hdecomp]
  have hsub : ‖(f (n + 2 * j) - g (n + 2 * j)) - (f n - g n)‖
      ≤ ‖f (n + 2 * j) - g (n + 2 * j)‖ + ‖f n - g n‖ := norm_sub_le _ _
  calc ‖(g (n + 2 * j) - g n) + ((f (n + 2 * j) - g (n + 2 * j)) - (f n - g n))‖
      ≤ ‖g (n + 2 * j) - g n‖ + ‖(f (n + 2 * j) - g (n + 2 * j)) - (f n - g n)‖ :=
        norm_add_le _ _
    _ ≤ (e / 4) * (n : ℝ) + ((e / 4) * (2 * (n : ℝ)) + (e / 4) * (n : ℝ)) := by
        linarith
    _ = e * (n : ℝ) := by ring


/-- The arithmetic residual and the analytic source carry the same
displacement estimate. -/
theorem displacementSmall_iff_source :
    DisplacementSmall B13WindowDelivery.frozenResidual ↔
      DisplacementSmall B13EarlyTransfer.source := by
  constructor
  · intro hfrozen
    exact displacementSmall_of_distance (f := B13EarlyTransfer.source)
      (g := B13WindowDelivery.frozenResidual) hfrozen B13WindowDelivery.frozen_distance
  · intro hsource
    have hd' : B13MeanTransfer.saving
        (fun n => B13WindowDelivery.frozenResidual n - B13EarlyTransfer.source n) := by
      have h := GoldbachB13Saving.saving_neg B13WindowDelivery.frozen_distance
      intro e he
      obtain ⟨N, hN⟩ := h e he
      exact ⟨N, fun n hn hev => by simpa [neg_sub] using hN n hn hev⟩
    exact displacementSmall_of_distance (f := B13WindowDelivery.frozenResidual)
      (g := B13EarlyTransfer.source) hsource hd'

end B13DisplacementTransfer
