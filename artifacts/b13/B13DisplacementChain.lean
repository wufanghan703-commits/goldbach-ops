import Conjectures.Goldbach.B13ConditionalKit
import Conjectures.Goldbach.B13TaskDisplacement
import Mathlib

/-! 鑻ュ洓涓垎閲忓悇婊¤冻 PartDisplacement锛堝嵆 DI 鍨嬭法琛屼及璁★級锛屽垯鍐荤粨鐩爣鎴愮珛銆?-/

namespace B13Chain

theorem statementTarget_of_kit
    (h : B13Kit.KitHyp) : B13Bridge.statementTarget := by
  have hd : GoldbachB13Energy.DisplacementSmall B13WindowDelivery.frozenResidual :=
    B13Kit.displacementSmall_of_kit h
  exact statementTarget_of_displacement_only hd

end B13Chain