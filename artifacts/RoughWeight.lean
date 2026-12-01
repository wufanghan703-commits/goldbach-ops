import Mathlib
import Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven

/-!
# Richert weighted-sieve bridge for the rough-even task

Published verified module `Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven`
contains (namespace `GoldbachRichert`)

* `penalty a y = sum_{q^e || a} e * max (1 - log q / log y) 0`,
* `factor_budget : (Omega a : R) - log a / log y <= penalty a y`,
* `weighted_count_le : (forall a in A, log a / log y <= b) -> b + lam <= r + 1 ->
    sum_{a in A} (1 - penalty a y / lam) <= #{a in A : Omega a <= r}`.

Here we specialise `A` to the shifted set `{n - p : p <= n prime, 2 <= n - p}` and
conclude: a positive weighted sum over the shifted values yields a prime `p` with
`Omega (n - p) <= r`, i.e. the conclusion shape of
`L-goldbach-finite-rough-four-fourteen`.

The remaining input is thus purely analytic: positivity of that weighted sum for
every even `n` in the two ranges.
-/

namespace RoughWeight

open Finset

/-- Primes `p <= n` with `2 <= n - p`. -/
def primeSet (n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter fun p => p.Prime).filter fun p => 2 ≤ n - p

theorem mem_primeSet {n p : ℕ} (hp : p ∈ primeSet n) :
    p ≤ n ∧ p.Prime ∧ 2 ≤ n - p := by
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpn, hpp⟩ := Finset.mem_filter.mp hp1
  exact ⟨by omega, hpp, hp2⟩

theorem image_inj {n : ℕ} :
    ∀ p ∈ primeSet n, ∀ q ∈ primeSet n, n - p = n - q → p = q := by
  intro p hp q hq h
  obtain ⟨hp1, -, -⟩ := mem_primeSet hp
  obtain ⟨hq1, -, -⟩ := mem_primeSet hq
  omega

/-- Richert's weighted count specialised to the shifted set: a positive weighted
sum over `n - p` gives a prime `p <= n` with `Omega (n - p) <= r`. -/
theorem exists_cardFactors_le_of_weighted_pos {n r : ℕ} {y b lam : ℝ} (hlam : 0 < lam)
    (hsize : ∀ p ∈ primeSet n, Real.log ((n - p : ℕ) : ℝ) / Real.log y ≤ b)
    (hbudget : b + lam ≤ (r : ℝ) + 1)
    (hpos : 0 < ∑ p ∈ primeSet n,
      (1 - GoldbachRichert.penalty (n - p) y / lam)) :
    ∃ p ∈ primeSet n, ArithmeticFunction.cardFactors (n - p) ≤ r := by
  classical
  set A : Finset ℕ := (primeSet n).image (fun p => n - p) with hA
  have hsum : ∑ a ∈ A, (1 - GoldbachRichert.penalty a y / lam)
      = ∑ p ∈ primeSet n, (1 - GoldbachRichert.penalty (n - p) y / lam) := by
    rw [hA]
    exact Finset.sum_image (fun p hp q hq h => image_inj p hp q hq h)
  have hsize' : ∀ a ∈ A, Real.log (a : ℝ) / Real.log y ≤ b := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    exact hsize p hp
  have hle := GoldbachRichert.weighted_count_le A r y b lam hlam hsize' hbudget
  rw [hsum] at hle
  have hcard : 0 < ((A.filter fun a => ArithmeticFunction.cardFactors a ≤ r).card : ℝ) := by
    linarith
  have hpos_card : 0 < (A.filter fun a => ArithmeticFunction.cardFactors a ≤ r).card := by
    exact_mod_cast hcard
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos_card
  obtain ⟨haA, harle⟩ := Finset.mem_filter.mp ha
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haA
  exact ⟨p, hp, harle⟩

/-- Same conclusion in the `primeFactorsList` formulation used by the frozen
statement of `L-goldbach-finite-rough-four-fourteen`. -/
theorem exists_length_le_of_weighted_pos {n r : ℕ} {y b lam : ℝ} (hlam : 0 < lam)
    (hsize : ∀ p ∈ primeSet n, Real.log ((n - p : ℕ) : ℝ) / Real.log y ≤ b)
    (hbudget : b + lam ≤ (r : ℝ) + 1)
    (hpos : 0 < ∑ p ∈ primeSet n,
      (1 - GoldbachRichert.penalty (n - p) y / lam)) :
    ∃ p ∈ primeSet n, (n - p).primeFactorsList.length ≤ r := by
  obtain ⟨p, hp, hle⟩ := exists_cardFactors_le_of_weighted_pos hlam hsize hbudget hpos
  exact ⟨p, hp, by rw [← ArithmeticFunction.cardFactors_apply]; exact hle⟩

end RoughWeight
