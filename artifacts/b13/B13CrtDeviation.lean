import Mathlib
import Conjectures.Goldbach.B13CrtGeneral
import Conjectures.Goldbach.B13CrtLower

/-!
# Deviation of the b13 counting expression from its main term

The counting expression `C n g h` is sandwiched between
`(n - 2 * edge) / lcm g h - 1` and `(n - 2 * edge) / lcm g h + 1`
(`card_ge_window`, `C_le_edge`), hence deviates from its main term by at
most one.  Weighted sums of such deviations are bounded by the sum of the
absolute weights.
-/

namespace B13CrtDeviation

/-- `C n g h` differs from `(n - 2 * edge) / lcm g h` by at most one. -/
theorem card_close_main {n g h edge : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hd : Nat.gcd g h ∣ n) (h2edge : 2 * edge ≤ n)
    (hLe : Nat.lcm g h + 2 * edge < n) :
    |((((Finset.Ico (edge + 1) (n - edge)).filter
          (fun t => g ∣ t ∧ h ∣ (n - t))).card : ℕ) : ℤ) -
        (((n - 2 * edge) / Nat.lcm g h : ℕ) : ℤ)| ≤ 1 := by
  have hLpos : 0 < Nat.lcm g h := Nat.lcm_pos hg hh
  have hm : Nat.lcm g h < n - 2 * edge := by omega
  have hqpos : 1 ≤ (n - 2 * edge) / Nat.lcm g h := Nat.div_pos (by omega) hLpos
  have hlow := B13CrtLower.card_ge_window hg hh hd h2edge hLe
  have hhigh := B13CrtGeneral.C_le_edge hg hh h2edge
  have hlow' : (n - 2 * edge) / Nat.lcm g h ≤
      ((Finset.Ico (edge + 1) (n - edge)).filter
        (fun t => g ∣ t ∧ h ∣ (n - t))).card + 1 := by omega
  have h1 : (((n - 2 * edge) / Nat.lcm g h : ℕ) : ℤ) ≤
      ((((Finset.Ico (edge + 1) (n - edge)).filter
        (fun t => g ∣ t ∧ h ∣ (n - t))).card : ℕ) : ℤ) + 1 := by
    exact_mod_cast hlow'
  have h2 : ((((Finset.Ico (edge + 1) (n - edge)).filter
        (fun t => g ∣ t ∧ h ∣ (n - t))).card : ℕ) : ℤ) ≤
      (((n - 2 * edge) / Nat.lcm g h : ℕ) : ℤ) + 1 := by
    exact_mod_cast hhigh
  refine abs_le.mpr ⟨by linarith, by linarith⟩

/-- Weighted sums of unit-bounded deviations are bounded by the total weight. -/
theorem abs_sum_dev_le {ι : Type*} (s : Finset ι) (w c m : ι → ℝ)
    (h : ∀ i ∈ s, |c i - m i| ≤ 1) :
    |∑ i ∈ s, w i * (c i - m i)| ≤ ∑ i ∈ s, |w i| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  calc |w i| * |c i - m i| ≤ |w i| * 1 :=
        mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg (w i))
    _ = |w i| := by rw [mul_one]

/-- Double sums of weighted unit deviations: the row-sum form used by `farCount`. -/
theorem abs_double_sum_dev_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (mh : κ → ℝ) (c m : ι → κ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ t, |c i j - m i j| ≤ 1) :
    |∑ i ∈ s, ∑ j ∈ t, w i * mh j * (c i j - m i j)| ≤
      ∑ i ∈ s, ∑ j ∈ t, |w i * mh j| := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  apply Finset.sum_le_sum
  intro i hi
  refine le_trans (abs_sum_dev_le t (fun j => w i * mh j) (c i) (m i) (h i hi)) ?_
  apply Finset.sum_le_sum
  intro j hj
  rfl

/-- Main-term bound: the `2*edge/L` part of the row sum is at most `2*edge` times
the total absolute weight (since `1/L ≤ 1`). -/
theorem abs_edge_main_le {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (mh : κ → ℝ) (L : ι → κ → ℕ) (edge : ℕ)
    (hL : ∀ i ∈ s, ∀ j ∈ t, 1 ≤ L i j) :
    |∑ i ∈ s, ∑ j ∈ t, w i * mh j * ((2 * (edge : ℝ)) / (L i j : ℝ))| ≤
      (2 * (edge : ℝ)) * ∑ i ∈ s, ∑ j ∈ t, |w i * mh j| := by
  have h1 : ∀ i ∈ s, ∀ j ∈ t,
      |w i * mh j * ((2 * (edge : ℝ)) / (L i j : ℝ))| ≤
        (2 * (edge : ℝ)) * |w i * mh j| := by
    intro i hi j hj
    rw [abs_mul, abs_mul]
    have hLpos : (0 : ℝ) ≤ (L i j : ℝ) := by positivity
    have hL1 : (1 : ℝ) ≤ (L i j : ℝ) := by exact_mod_cast hL i hi j hj
    have hdiv : |((2 * (edge : ℝ)) / (L i j : ℝ))| ≤ 2 * (edge : ℝ) := by
      rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * (edge : ℝ)), abs_of_nonneg hLpos]
      exact div_le_self (by positivity) hL1
    calc |w i| * |mh j| * |((2 * (edge : ℝ)) / (L i j : ℝ))|
        ≤ |w i| * |mh j| * (2 * (edge : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = (2 * (edge : ℝ)) * (|w i| * |mh j|) := by ring
  calc |∑ i ∈ s, ∑ j ∈ t, w i * mh j * ((2 * (edge : ℝ)) / (L i j : ℝ))|
      = |∑ i ∈ s, ∑ j ∈ t, (w i * mh j) * ((2 * (edge : ℝ)) / (L i j : ℝ))| := by
        simp only [mul_assoc]
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, |w i * mh j * ((2 * (edge : ℝ)) / (L i j : ℝ))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, (2 * (edge : ℝ)) * |w i * mh j| := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact h1 i hi j hj
    _ = (2 * (edge : ℝ)) * ∑ i ∈ s, ∑ j ∈ t, |w i * mh j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]

end B13CrtDeviation
