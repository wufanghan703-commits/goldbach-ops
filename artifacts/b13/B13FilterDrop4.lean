import Conjectures.Goldbach.B13FilterDrop3

namespace B13D

/-- The inner term of `insideLow`. -/
noncomputable def insideLowTerm (n : ℕ) (g h : ℕ) (i : ℕ × ℕ) (j : Σ _ : ℕ, ℕ) : ℂ :=
  @ite ℂ (lowKept n g h) (Classical.propDecidable _)
    (w n i*((-(mu j.2 : ℂ))*(Lam j.1 : ℂ))*
      (@ite ℂ (near n i h ∧ g.gcd h ∣ n)
        (@instDecidableAnd (near n i h) (g.gcd h ∣ n)
          (Classical.propDecidable _) ((g.gcd h).decidable_dvd n))
        (inverseRamp n h g : ℂ) (symmetric n g h 0 : ℂ))) 0

lemma insideLow_eq_sum (n : ℕ) :
    insideLow n = ∑ i ∈ X n, ∑ j ∈ longLow n, insideLowTerm n (u i) (vl j) i j := rfl

/-- `insideLow` also does not change when the redundant `p ∣ n` filter is dropped. -/
theorem insideLow_filter_drop (n : ℕ) (hn : 0 < n) :
    insideLow n
      = ∑ i ∈ X n,
          ∑ j ∈ ((Y n).filter (fun j => j.1.Prime)).filter (fun j => ¬ vl j ≤ stepCap n),
            insideLowTerm n (u i) (vl j) i j := by
  classical
  rw [insideLow_eq_sum]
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
  refine B13D.sum_filter_and_third (Y n) (fun j => insideLowTerm n (u i) (vl j) i j)
    (fun j => j.1.Prime) (fun j => ¬ j.1 ∣ n) (fun j => ¬ vl j ≤ stepCap n) ?_
  intro j hj hA hS hne
  intro hpn
  have hlow : lowKept n (u i) (vl j) := by
    by_contra hk
    have hzero : insideLowTerm n (u i) (vl j) i j = 0 := by
      unfold insideLowTerm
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
