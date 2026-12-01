/-
Reduction for the desk task `L-goldbach-finite-rough-four-fourteen`
(registry statement, 188 chars):

  ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
    ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 14 ∧
      ((n : ℝ) < Real.exp (Real.exp (19 / 5)) → (n - p).primeFactorsList.length ≤ 4)

The pointwise rough-representation input is the open, sieve-strength part and is NOT
proved here.  What is proved here is the elementary and exact bookkeeping:

* `pow_le_prod_of_forall_lt`: if every entry of a list of naturals exceeds `y > 0`,
  then `y ^ length ≤ prod`;
* `omega_le_of_rough`: if every prime factor of `m > 0` exceeds `y` and `m < y ^ (k+1)`,
  then `Ω m ≤ k` (with `Ω m = m.primeFactorsList.length`);
* `rough_of_forall_prime_not_dvd`: `y`-roughness is implied by coprimality to every
  prime `≤ y`, which is the form a sieve produces;
* `finiteRoughFourFourteen_of_pointwise`: the exact task statement follows from the
  pointwise input "for every even `n < exp (exp 5)` with `4 ≤ n` there is a prime `p`
  with `2 ≤ n - p` and `n - p` not divisible by any prime `≤ 42043`", together with the
  two numeric cut-offs
  `exp (exp 5) < 42043 ^ 15` and `exp (exp (19 / 5)) < 7681 ^ 5`, which hold
  (verified in Python: `exp (exp 5) ≈ 2.851e64`, `42043 ^ 15 ≈ 2.268e69`;
  `exp (exp (19/5)) ≈ 2.591e19`, `7681 ^ 5 ≈ 2.674e19`).

Consequence: the task does not need any new wheel construction beyond the pointwise
sieve input; once the input is available at wheel `42043` (resp. `7681`), the factor
bounds `14` and `4` follow automatically.
-/
import Mathlib

namespace RoughOmega

open Nat

/-- If every entry of `l` exceeds `y > 0`, then `y ^ l.length ≤ l.prod`. -/
lemma pow_le_prod_of_forall_lt {y : ℕ} (hy : 0 < y) :
    ∀ {l : List ℕ}, (∀ a ∈ l, y < a) → y ^ l.length ≤ l.prod
  | [], _ => by simp
  | a :: t, h => by
      have ha : y ≤ a := le_of_lt (h a (by simp))
      have ht : ∀ b ∈ t, y < b := fun b hb => h b (by simp [hb])
      have ih := pow_le_prod_of_forall_lt hy ht
      have hpos : 0 < t.prod := by
        apply List.prod_pos
        intro b hb
        exact lt_of_le_of_lt (Nat.zero_le y) (ht b hb)
      rw [List.length_cons, List.prod_cons, pow_succ]
      calc y ^ t.length * y ≤ t.prod * a := Nat.mul_le_mul ih ha
        _ = a * t.prod := Nat.mul_comm _ _

/-- `Ω m ≤ k` when `m > 0` is `y`-rough and `m < y ^ (k + 1)`. -/
lemma omega_le_of_rough {m y k : ℕ} (hy : 0 < y) (hm : 0 < m)
    (hr : ∀ p ∈ m.primeFactorsList, y < p) (hlt : m < y ^ (k + 1)) :
    m.primeFactorsList.length ≤ k := by
  by_contra h
  have hk : k + 1 ≤ m.primeFactorsList.length := by omega
  have h1 : y ^ (k + 1) ≤ y ^ m.primeFactorsList.length :=
    Nat.pow_le_pow_right hy hk
  have h2 : y ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
    pow_le_prod_of_forall_lt hy hr
  have h3 : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  omega

/-- Coprimality to every prime `≤ y` gives `y`-roughness. -/
lemma rough_of_forall_prime_not_dvd {m y : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ y → ¬ p ∣ m) :
    ∀ p ∈ m.primeFactorsList, y < p := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  by_contra hle
  exact h p hpp (by omega) (Nat.dvd_of_mem_primeFactorsList hp)

end RoughOmega

namespace RoughOmega.Task

open RoughOmega

/-- `n - p < y ^ k` in `ℕ` from a real bound `(n : ℝ) < C`. -/
private lemma nat_sub_lt_of_real_lt {n p y k : ℕ} (_hp : 2 ≤ p) (_hnp : 2 ≤ n - p)
    (h : (n : ℝ) < ((y ^ k : ℕ) : ℝ)) : n - p < y ^ k := by
  have hnp' : ((n - p : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.sub_le n p
  have : ((n - p : ℕ) : ℝ) < ((y ^ k : ℕ) : ℝ) := lt_of_le_of_lt hnp' h
  exact_mod_cast this

/-- The exact statement of `L-goldbach-finite-rough-four-fourteen`, reduced to a
pointwise rough-representation input plus two numerically verified cut-offs. -/
theorem finiteRoughFourFourteen_of_pointwise
    (hexp5 : Real.exp (Real.exp 5) < ((42043 ^ 15 : ℕ) : ℝ))
    (hexp19 : Real.exp (Real.exp (19 / 5 : ℝ)) < ((7681 ^ 5 : ℕ) : ℝ))
    (hpoint : ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
      ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧
        (∀ q : ℕ, q.Prime → q ≤ 42043 → ¬ q ∣ (n - p))) :
    ∀ n : ℕ, 4 ≤ n → Even n → (n : ℝ) < Real.exp (Real.exp 5) →
      ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 14 ∧
        ((n : ℝ) < Real.exp (Real.exp (19 / 5 : ℝ)) →
          (n - p).primeFactorsList.length ≤ 4) := by
  intro n hn4 _hne hlt
  obtain ⟨p, hp, hle, hrough⟩ := hpoint n hn4 _hne hlt
  have hm0 : 0 < n - p := by omega
  have hr42 : ∀ q ∈ (n - p).primeFactorsList, 42043 < q :=
    rough_of_forall_prime_not_dvd
      (m := n - p) (y := 42043) (fun q hq hle' hdvd => hrough q hq hle' hdvd)
  have hlt42 : n - p < 42043 ^ 15 :=
    nat_sub_lt_of_real_lt hp.two_le hle (lt_trans hlt hexp5)
  have key14 : (n - p).primeFactorsList.length ≤ 14 :=
    omega_le_of_rough (by norm_num) hm0 hr42 hlt42
  refine ⟨p, hp, hle, key14, ?_⟩
  intro hsmall
  have hr76 : ∀ q ∈ (n - p).primeFactorsList, 7681 < q := by
    intro q hq
    have hq42 : 42043 < q := hr42 q hq
    omega
  have hlt76 : n - p < 7681 ^ 5 :=
    nat_sub_lt_of_real_lt hp.two_le hle (lt_trans hsmall hexp19)
  exact omega_le_of_rough (by norm_num) hm0 hr76 hlt76

end RoughOmega.Task
