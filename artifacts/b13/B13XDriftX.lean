import Conjectures.Goldbach.B13DriftSplit
import Conjectures.Goldbach.B13XDriftTotal

namespace B13D

/-- Row-count bound for the drift of the frozen `X` set:
`X m` loses at most the rows below the new lower bounds and gains at most the
rows above the old upper bounds. -/
theorem X_sdiff_card_le (n m : ℕ) :
    (X m \ X n).card
      ≤ (B1 m - B1 n) * (m / (U m + 1)) + (U n - U m) * (m / (U m + 1))
        + (B1 m - U m) * (Lcap n / (U m + 1)) + (B1 m - U m) * (m - n) := by
  have h1 : X m = B13XDrift.Xf U B1 Lcap m := rfl
  have h2 : X n = B13XDrift.Xf U B1 Lcap n := rfl
  rw [h1, h2]
  exact B13XDrift.Xf_sdiff_card_le n m

end B13D
