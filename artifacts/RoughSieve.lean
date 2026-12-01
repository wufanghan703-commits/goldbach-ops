import Mathlib

/-!
# The sifted-set interface for `L-goldbach-finite-rough-four-fourteen`

The frozen task asks: for every even `n` below `exp (exp 5)` there is a prime `p`
with `2 ≤ n - p` and at most 14 prime factors counted with multiplicity, and
moreover at most 4 of them when `n < exp (exp (19/5))`.

This file isolates the only remaining mathematical input: the sifted set
`sift n y = {p ≤ n : p prime, 2 ≤ n - p, n - p has no prime factor < y}` is
nonempty for every even `n` in the two ranges, with `y = 42043` and `y = 7681`
respectively. Everything else is discharged here:
if `s = n - p < y^(r+1)` and every prime factor of `s` is `≥ y`, then
`y^(Ω s) ≤ s < y^(r+1)`, hence `Ω s ≤ r`.
-/

namespace RoughSieve

/-- The sifted set: primes `p ≤ n` with `2 ≤ n - p` such that `n - p` has no
prime factor `< z`. -/
def sift (n z : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p =>
    p.Prime ∧ 2 ≤ n - p ∧
      ((Finset.Ico 2 z).filter fun q => q.Prime ∧ q ∣ n - p) = ∅

/-- Every element of the sifted set is a prime `p ≤ n` with `2 ≤ n - p` and no
prime factor of `n - p` below `z`. -/
theorem mem_sift {n z p : ℕ} (hp : p ∈ sift n z) :
    p.Prime ∧ 2 ≤ n - p ∧
      ((Finset.Ico 2 z).filter fun q => q.Prime ∧ q ∣ n - p) = ∅ :=
  (Finset.mem_filter.mp hp).2

/-- No prime `q < z` divides `n - p` for `p` in the sifted set. -/
theorem not_dvd_of_mem_sift {n z p q : ℕ} (hp : p ∈ sift n z) (hq : q.Prime) (hqz : q < z) :
    ¬ q ∣ n - p := by
  obtain ⟨-, -, hempty⟩ := mem_sift hp
  intro hdiv
  have hmem : q ∈ (Finset.Ico 2 z).filter (fun q => q.Prime ∧ q ∣ n - p) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq.two_le, hqz⟩, hq, hdiv⟩
  rw [hempty] at hmem
  exact absurd hmem (by simp)

/-- Product bound: a list all of whose entries are at least `y` has product at
least `y ^ (length)`. -/
theorem pow_le_prod_of_forall_le {y : ℕ} :
    ∀ {l : List ℕ}, (∀ a ∈ l, y ≤ a) → y ^ l.length ≤ l.prod := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x xs ih =>
    intro h
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

/-- If `s > 0` has no prime factor below `y` and `s < y ^ (r+1)`, then `s` has at
most `r` prime factors counted with multiplicity. -/
theorem omega_le_of_no_prime_factor_lt {s y r : ℕ} (hy : 0 < y) (hs0 : 0 < s)
    (hlt : s < y ^ (r + 1)) (h : ∀ q, q.Prime → q < y → ¬ q ∣ s) :
    s.primeFactorsList.length ≤ r := by
  have hrough : ∀ a ∈ s.primeFactorsList, y ≤ a := by
    intro a ha
    have hprime : a.Prime := Nat.prime_of_mem_primeFactorsList ha
    have hdvd : a ∣ s := Nat.dvd_of_mem_primeFactorsList ha
    by_contra hle
    exact h a hprime (not_le.mp hle) hdvd
  have hprod : y ^ s.primeFactorsList.length ≤ s := by
    have := pow_le_prod_of_forall_le (y := y) hrough
    rwa [Nat.prod_primeFactorsList (by omega : s ≠ 0)] at this
  by_contra hcon
  have hge : r + 1 ≤ s.primeFactorsList.length := by omega
  have hpow : y ^ (r + 1) ≤ y ^ s.primeFactorsList.length :=
    Nat.pow_le_pow_right hy hge
  omega

/-- The task's conclusion for one `n`, from nonemptiness of the sifted set: a
prime `p` with `2 ≤ n - p` and `Ω (n - p) ≤ r`. -/
theorem exists_prime_omega_le_of_sift_nonempty {n y r : ℕ} (hy : 0 < y) (hn : 4 ≤ n)
    (hne : (sift n y).Nonempty) (hpow : n ≤ y ^ (r + 1)) :
    ∃ p, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ r := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hprime, h2, -⟩ := mem_sift hp
  have hp2 : 2 ≤ p := hprime.two_le
  have hprange : p < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hple : p ≤ n := by omega
  have hpos : 0 < n - p := by omega
  have hlt : n - p < n := by omega
  have hlt' : n - p < y ^ (r + 1) := lt_of_lt_of_le hlt hpow
  refine ⟨p, hprime, h2, omega_le_of_no_prime_factor_lt hy hpos hlt' ?_⟩
  intro q hq hqy
  exact not_dvd_of_mem_sift hp hq hqy

end RoughSieve
