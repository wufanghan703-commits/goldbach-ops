import Mathlib
import Conjectures.Goldbach.B13FPrimeDrift

/-!
# b13: drift of the full row weight

Combines the divisor-window drift and the prime-factor window drift into a
single bound for `rowWeight U PL n i`.
-/

open Finset

namespace B13WeightDrift3

open B13FPrimeDrift

set_option maxHeartbeats 1000000

/-- The divisor part of the row weight: a sum of `μ` over divisors above `U`. -/
noncomputable def muWeight (U a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors, (if U < d then (ArithmeticFunction.moebius d : ℝ) else 0)

/-- The full row weight: divisor part times prime-factor part. -/
noncomputable def rowWeight (U PL : ℕ → ℕ) (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  muWeight (U n) i.1 * FPrime (PL n) i.2

/-- Moving the divisor cut-off `U` to `V ≥ U` changes `muWeight` by at most `V - U`. -/
theorem muWeight_drift {U V a : ℕ} (hUV : U ≤ V) :
    |muWeight U a - muWeight V a| ≤ ((V - U : ℕ) : ℝ) := by
  classical
  have hpt : ∀ d, |(if U < d then (ArithmeticFunction.moebius d : ℝ) else 0) -
      (if V < d then (ArithmeticFunction.moebius d : ℝ) else 0)| ≤
      (if U < d ∧ d ≤ V then (1 : ℝ) else 0) := by
    intro d
    by_cases h1 : U < d
    · by_cases h2 : V < d
      · have hcond : ¬ (U < d ∧ d ≤ V) := fun h => (not_lt.mpr h.2) h2
        rw [if_pos h1, if_pos h2, if_neg hcond, sub_self, abs_zero]
      · have hcond : U < d ∧ d ≤ V := ⟨h1, not_lt.mp h2⟩
        rw [if_pos h1, if_neg h2, if_pos hcond, sub_zero]
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        simpa using hμ
    · have hcond : ¬ (U < d ∧ d ≤ V) := fun h => h1 h.1
      rw [if_neg h1, if_neg (fun h2 => h1 (lt_of_le_of_lt hUV h2)), if_neg hcond, sub_self,
        abs_zero]
  have hcard : (a.divisors.filter (fun d => U < d ∧ d ≤ V)).card ≤ V - U := by
    have hmaps : Set.MapsTo (fun d : ℕ => d) ↑(a.divisors.filter (fun d => U < d ∧ d ≤ V))
        ↑(Finset.Ioc U V) := by
      intro d hd
      exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hd).2
    have := Finset.card_le_card_of_injOn (fun d : ℕ => d) hmaps
      (fun _ _ _ _ h => h)
    simpa [Nat.card_Ioc] using this
  calc |muWeight U a - muWeight V a|
      = |∑ d ∈ a.divisors, ((if U < d then (ArithmeticFunction.moebius d : ℝ) else 0) -
          (if V < d then (ArithmeticFunction.moebius d : ℝ) else 0))| := by
        rw [muWeight, muWeight, ← Finset.sum_sub_distrib]
    _ ≤ ∑ d ∈ a.divisors, |((if U < d then (ArithmeticFunction.moebius d : ℝ) else 0) -
          (if V < d then (ArithmeticFunction.moebius d : ℝ) else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ a.divisors, (if U < d ∧ d ≤ V then (1 : ℝ) else 0) :=
        Finset.sum_le_sum (fun d _ => hpt d)
    _ = ∑ d ∈ a.divisors.filter (fun d => U < d ∧ d ≤ V), (1 : ℝ) := by
        rw [Finset.sum_filter]
    _ = ((a.divisors.filter (fun d => U < d ∧ d ≤ V)).card : ℝ) := by simp
    _ ≤ ((V - U : ℕ) : ℝ) := by exact_mod_cast hcard

/-- Drift of the full row weight between two windows. -/
theorem rowWeight_drift {U PL : ℕ → ℕ} {n m : ℕ} {i : ℕ × ℕ} {D E : ℝ}
    (hU : U n ≤ U m) (hPL : PL n ≤ PL m) (hm : 0 < i.2)
    (hD : |muWeight (U n) i.1| ≤ D) (hE : |FPrime (PL m) i.2| ≤ E) :
    |rowWeight U PL n i - rowWeight U PL m i| ≤
      ((U m - U n : ℕ) : ℝ) * E + D * (4 * ((PL m - PL n : ℕ) : ℝ) * Real.log i.2) := by
  set a := muWeight (U n) i.1 with ha
  set a' := muWeight (U m) i.1 with ha'
  set b := FPrime (PL n) i.2 with hb
  set b' := FPrime (PL m) i.2 with hb'
  have hAB : rowWeight U PL n i - rowWeight U PL m i = (a - a') * b' + a * (b - b') := by
    simp only [rowWeight, ha, ha', hb, hb']
    ring
  have hμ : |a - a'| ≤ ((U m - U n : ℕ) : ℝ) := muWeight_drift (a := i.1) hU
  have hF : |b - b'| ≤ 4 * ((PL m - PL n : ℕ) : ℝ) * Real.log i.2 :=
    abs_FPrime_sub_le hPL hm
  have h1 : |(a - a') * b'| ≤ ((U m - U n : ℕ) : ℝ) * E := by
    rw [abs_mul]
    exact mul_le_mul hμ hE (abs_nonneg b') (by positivity)
  have h2 : |a * (b - b')| ≤ D * (4 * ((PL m - PL n : ℕ) : ℝ) * Real.log i.2) := by
    rw [abs_mul]
    exact mul_le_mul hD hF (abs_nonneg (b - b')) (le_trans (abs_nonneg a) hD)
  calc |rowWeight U PL n i - rowWeight U PL m i|
      = |(a - a') * b' + a * (b - b')| := by rw [hAB]
    _ ≤ |(a - a') * b'| + |a * (b - b')| := by
        have hdiff : a - a' = 0 ∨ a - a' ≠ 0 := em _
        rw [show (a - a') * b' + a * (b - b') = (a - a') * b' - (-(a * (b - b'))) by ring]
        rw [abs_sub_le_iff]
        constructor <;> linarith [le_abs_self ((a - a') * b'), neg_le_abs ((a - a') * b'), le_abs_self (a * (b - b')), neg_le_abs (a * (b - b'))]
    _ ≤ ((U m - U n : ℕ) : ℝ) * E + D * (4 * ((PL m - PL n : ℕ) : ℝ) * Real.log i.2) :=
        add_le_add h1 h2

end B13WeightDrift3