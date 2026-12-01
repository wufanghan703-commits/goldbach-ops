import Mathlib

/-!
# The sifted-set interface for `L-goldbach-finite-rough-four-fourteen`

The frozen task asks: for every even `n` below `exp (exp 5)` there is a prime `p`
with `2 ≤ n - p` and at most 14 prime factors counted with multiplicity, and
moreover at most 4 of them when `n < exp (exp (19/5))`.

This file isolates the only remaining mathematical input: the sifted set
`sift n y = {p ≤ n : p prime, 2 ≤ n - p, n - p has no prime factor < y}` is
nonempty for every even `n` in the two ranges, with `y = 42043` and `y = 8209`.
Everything else is discharged here:

* `omega_le_of_no_prime_factor_lt`: if `s = n - p > 0` has no prime factor below
  `y` and `s < y^(r+1)` then `Ω s ≤ r` (product bound `y^(Ω s) ≤ s`);
* `cut14`, `cut4`: the numerical range bounds
  `exp (exp 5) < 42043^15` and `exp (exp (19/5)) < 8209^5`, both proved from
  `Real.exp_one_lt_d9` (i.e. `e < 2.719`) by integer exponent arithmetic;
* `finiteRoughFourFourteen_of_sift`: the frozen statement, from the two
  nonemptiness hypotheses.

The mathematical content left is exactly `sift` nonemptiness — the weighted
sieve (desk FR-9017) that this project has not yet published.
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
theorem exists_prime_omega_le_of_sift_nonempty {n y r : ℕ} (hy : 0 < y) (_hn : 4 ≤ n)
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
  exact ⟨p, hprime, h2, omega_le_of_no_prime_factor_lt hy hpos hlt'
    (fun q hq hqy => not_dvd_of_mem_sift hp hq hqy)⟩

/-- `e < 2.719` and powers: `exp k < (2719/1000)^k` for natural `k`. -/
theorem exp_nat_bound (k : ℕ) : Real.exp (k : ℝ) ≤ (2719 / 1000 : ℝ) ^ k := by
  rw [show Real.exp (k : ℝ) = Real.exp 1 ^ k by simp]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _

/-- `exp 5 < 149`. -/
theorem exp_five_lt : Real.exp 5 < 149 :=
  (exp_nat_bound 5).trans_lt (by norm_num)

/-- `exp 45 < 8209 ^ 5`. -/
theorem exp_45_lt : Real.exp 45 < (8209 : ℝ) ^ 5 :=
  (exp_nat_bound 45).trans_lt (by norm_num)

/-- `exp (19/5) < 45`, from `exp 19 = (exp (19/5))^5 < 45^5`. -/
theorem exp_nineteen_fifth_lt : Real.exp (19 / 5) < 45 := by
  have h5 : (Real.exp (19 / 5 : ℝ)) ^ 5 = Real.exp 19 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlt : Real.exp 19 < (45 : ℝ) ^ 5 :=
    (exp_nat_bound 19).trans_lt (by norm_num)
  rw [← h5] at hlt
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num : (0:ℝ) ≤ 45) hlt

/-- Range bound for the tall branch: `exp (exp 5) < 42043 ^ 15`. -/
theorem cut14 : Real.exp (Real.exp 5) < (42043 : ℝ) ^ 15 :=
  (Real.exp_lt_exp.mpr exp_five_lt).trans ((exp_nat_bound 149).trans_lt (by norm_num))

/-- Range bound for the small branch: `exp (exp (19/5)) < 8209 ^ 5`. -/
theorem cut4 : Real.exp (Real.exp (19 / 5)) < (8209 : ℝ) ^ 5 :=
  (Real.exp_lt_exp.mpr exp_nineteen_fifth_lt).trans exp_45_lt

/-- Main assembly: the frozen statement follows from nonemptiness of the two
sifted sets. -/
theorem finiteRoughFourFourteen_of_sift
    (h14 : ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
      (sift n 42043).Nonempty)
    (h4 : ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp (19 / 5)) →
      (sift n 8209).Nonempty) :
    ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
      ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 14 ∧
        ((n : ℝ) < Real.exp (Real.exp (19 / 5)) → (n - p).primeFactorsList.length ≤ 4) := by
  intro n hn he hmax
  by_cases hsmall : (n : ℝ) < Real.exp (Real.exp (19 / 5))
  · have hle : (n : ℝ) < (8209 : ℝ) ^ 5 := hsmall.trans cut4
    have hnat : n ≤ 8209 ^ 5 := by exact_mod_cast hle.le
    obtain ⟨p, hp, h2, hlen⟩ :=
      exists_prime_omega_le_of_sift_nonempty (by norm_num : 0 < 8209) hn
        (h4 n hn he hsmall) hnat
    exact ⟨p, hp, h2, by omega, fun _ => hlen⟩
  · have hle : (n : ℝ) < (42043 : ℝ) ^ 15 := hmax.trans cut14
    have hnat : n ≤ 42043 ^ 15 := by exact_mod_cast hle.le
    obtain ⟨p, hp, h2, hlen⟩ :=
      exists_prime_omega_le_of_sift_nonempty (by norm_num : 0 < 42043) hn
        (h14 n hn he hmax) hnat
    exact ⟨p, hp, h2, by omega, fun hx => absurd hx hsmall⟩

end RoughSieve
