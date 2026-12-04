import Conjectures.Goldbach.B13FilterDrop3
import Conjectures.Goldbach.B13XDrift

namespace B13D

/-- `X n` is definitionally the `Xf` set at its own parameters. -/
theorem X_eq_Xf (n : ℕ) : X n = B13XDrift.Xf (U n) (B1 n) (Lcap n) n := rfl

end B13D
