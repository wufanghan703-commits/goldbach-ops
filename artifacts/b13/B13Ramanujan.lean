import Mathlib

/-!
# B13 fully-summable divisor sums (x = 0 case)

The complete divisor sum `∑_{f | A} c_f(0) = ∑_{f | A} φ(f) = A` is the `x = 0`
instance of the Ramanujan-sum identity.  This is purely arithmetic, so it is
kernel-checkable without any analytic input.
-/

namespace B13Ram

open Finset

/-- `∑_{f | A} φ(f) = A` in `ℂ` (the `x = 0` complete divisor sum). -/
theorem sum_divisors_totient_complex (A : ℕ) :
    (∑ f ∈ Nat.divisors A, (Nat.totient f : ℂ)) = (A : ℂ) := by
  have h : (∑ f ∈ Nat.divisors A, Nat.totient f) = A := Nat.sum_totient A
  exact_mod_cast h

/-- The same identity over `ℕ`. -/
theorem sum_divisors_totient (A : ℕ) :
    (∑ f ∈ Nat.divisors A, Nat.totient f) = A :=
  Nat.sum_totient A


end B13Ram
