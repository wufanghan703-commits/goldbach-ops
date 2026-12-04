import Conjectures.Goldbach.B13FilterDrop2

namespace B13D

/-- The inner term of `farCount` (same shape as the frozen statement). -/
noncomputable def farCountTerm (n : ℕ) (g h : ℕ) (i : ℕ × ℕ) (j : Σ _ : ℕ, ℕ) : ℂ :=
  @ite ℂ (lowKept n g h ∧ g.gcd h ∣ n ∧ ¬(g*h ≤ narrowProduct n)) (Classical.propDecidable _)
    (w n i*((-(mu j.2 : ℂ))*(Lam j.1 : ℂ))*
      (@ite ℂ (diagonal n g h) (Classical.propDecidable _) 0
        (if g ≤ ⌊(n : ℝ)^(217/512 : ℝ)⌋₊ then 0 else
          (C n g h : ℂ) - ((g.gcd h : ℝ)*((n : ℝ)/((g : ℝ)*(h : ℝ))) : ℂ)))) 0

lemma farCount_eq_sum (n : ℕ) :
    farCount n = ∑ i ∈ X n, ∑ j ∈ longLow n, farCountTerm n (u i) (vl j) i j := rfl

/-- Dropping a filter conjunct `B` from a triple conjunction does not change the
sum, provided every non-zero summand satisfies `B` on the `A ∧ S` part. -/
lemma sum_filter_and_third {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β)
    (A B S : α → Prop) [DecidablePred A] [DecidablePred B] [DecidablePred S]
    [DecidablePred (fun x => A x ∧ B x ∧ S x)] [DecidablePred (fun x => A x ∧ S x)]
    (h : ∀ x ∈ s, A x → S x → f x ≠ 0 → B x) :
    (∑ x ∈ s.filter (fun x => A x ∧ B x ∧ S x), f x)
      = ∑ x ∈ s.filter (fun x => A x ∧ S x), f x := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hA : A x
  · by_cases hS : S x
    · by_cases hB : B x
      · simp [hA, hS, hB]
      · have hzero : f x = 0 := by
          by_contra hne
          exact hB (h x hx hA hS hne)
        simp [hA, hS, hB, hzero]
    · simp [hA, hS]
  · simp [hA]

/-- Dropping the `¬ p ∣ n` conjunct from `longLow` leaves `farCount` unchanged:
the `p ∣ n` rows contribute zero because `lowKept` already forces
`gcd (vl j) n ≤ n^{1/128} < p`. -/
theorem farCount_filter_drop (n : ℕ) (hn : 0 < n) :
    farCount n
      = ∑ i ∈ X n,
          ∑ j ∈ ((Y n).filter (fun j => j.1.Prime)).filter (fun j => ¬ vl j ≤ stepCap n),
            farCountTerm n (u i) (vl j) i j := by
  classical
  rw [farCount_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hL : longLow n
      = (Y n).filter (fun j => j.1.Prime ∧ (¬ j.1 ∣ n) ∧ ¬ vl j ≤ stepCap n) := by
    unfold longLow
    rw [Finset.filter_filter]
    ext j
    simp only [Finset.mem_filter]
    tauto
  have hR : ((Y n).filter (fun j => j.1.Prime)).filter (fun j => ¬ vl j ≤ stepCap n)
      = (Y n).filter (fun j => j.1.Prime ∧ ¬ vl j ≤ stepCap n) := by
    rw [Finset.filter_filter]
  rw [hL, hR]
  refine B13D.sum_filter_and_third (Y n) (fun j => farCountTerm n (u i) (vl j) i j)
    (fun j => j.1.Prime) (fun j => ¬ j.1 ∣ n) (fun j => ¬ vl j ≤ stepCap n) ?_
  intro j hj hA hS hne
  intro hpn
  have hlow : lowKept n (u i) (vl j) := by
    by_contra hk
    have hzero : farCountTerm n (u i) (vl j) i j = 0 := by
      unfold farCountTerm
      simp [hk]
    exact hne hzero
  have hg : Nat.gcd (vl j) n ≤ ⌊(n:ℝ)^(1/128:ℝ)⌋₊ := B13D.gcd_bound_of_lowKept hlow
  have hjp : j.1 ∣ vl j := by
    unfold vl
    exact dvd_mul_left j.1 j.2
  have hU : U n < j.1 := (Finset.mem_Ioc.mp (Finset.mem_sigma.mp hj).1).1
  have hfloor : ⌊(n:ℝ)^(1/128:ℝ)⌋₊ ≤ U n := B13D.floor_1128_le_U (by omega)
  have hgt : ⌊(n:ℝ)^(1/128:ℝ)⌋₊ < j.1 := by omega
  exact (B13D.not_dvd_of_gcd_bound hA hn hgt hjp hg) hpn

end B13D
