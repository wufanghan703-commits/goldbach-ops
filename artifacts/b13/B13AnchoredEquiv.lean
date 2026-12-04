import Mathlib
import Conjectures.Goldbach.B13AnchoredMean

/-!
# 锚定均方的反向不等式：Df ≤ 18·meanf + 2·A²

与 `energy_le`（`A² ≤ 2·Df + 18·meanf`）合起来，在窗口均值趋于 0 时
`Df → 0` 与 `A → 0` 等价。
-/

namespace B13Anchored

open Finset

private lemma sq_le_sq_of_le_rev {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : 0 ≤ 3*b + c)
    (h : a ≤ 3*b + c) : a^2 ≤ 18*b^2 + 2*c^2 := by
  have h1 : a^2 ≤ (3*b + c)^2 := pow_le_pow_left₀ ha h 2
  have h2 : (3*b + c)^2 ≤ 18*b^2 + 2*c^2 := by nlinarith [sq_nonneg (3*b - c)]
  linarith

theorem Df_le (f : ℕ → ℂ) {n H : ℕ} (hn : 0 < n) (hH : H ≤ n) :
    Df f n H ≤ 18 * meanf f n H + 2 * (‖f n‖ / (n:ℝ))^2 := by
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hH1 : (0:ℝ) < ((H+1 : ℕ) : ℝ) := by positivity
  set A : ℝ := ‖f n‖ / (n:ℝ) with hA
  set Sd : ℝ := ∑ j ∈ range (H+1), (‖f n - f (n + 2*j)‖ / (n:ℝ))^2 with hSd
  set Sa : ℝ := ∑ j ∈ range (H+1), (‖f (n + 2*j)‖ / ((n + 2*j : ℕ) : ℝ))^2 with hSa
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hkey : ∀ j ∈ range (H+1),
      (‖f n - f (n + 2*j)‖ / (n:ℝ))^2
        ≤ 18 * (‖f (n + 2*j)‖ / ((n + 2*j : ℕ) : ℝ))^2 + 2 * A^2 := by
    intro j hj
    have hjH : j ≤ H := by
      have hmem := mem_range.mp hj
      omega
    have hjn : j ≤ n := le_trans hjH hH
    have hjnR : (j:ℝ) ≤ (n:ℝ) := by exact_mod_cast hjn
    have hcast : ((n + 2*j : ℕ) : ℝ) = (n:ℝ) + 2*(j:ℝ) := by push_cast; ring
    have hj0 : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    have hle : (n:ℝ) ≤ ((n + 2*j : ℕ) : ℝ) := by rw [hcast]; linarith
    have hle3 : ((n + 2*j : ℕ) : ℝ) ≤ 3*(n:ℝ) := by rw [hcast]; linarith
    have hpos : (0:ℝ) < ((n + 2*j : ℕ) : ℝ) := lt_of_lt_of_le hnR hle
    set b : ℝ := ‖f (n + 2*j)‖ / ((n + 2*j : ℕ) : ℝ) with hb
    set d : ℝ := ‖f n - f (n + 2*j)‖ / (n:ℝ) with hd
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    have hd0 : 0 ≤ d := by rw [hd]; positivity
    have hsub : ‖f n - f (n + 2*j)‖ ≤ ‖f n‖ + ‖f (n + 2*j)‖ := norm_sub_le ..
    have h1 : d ≤ (‖f n‖ + ‖f (n + 2*j)‖) / (n:ℝ) := by
      rw [hd]
      exact div_le_div_of_nonneg_right hsub (le_of_lt hnR)
    have h2 : ‖f (n + 2*j)‖ / (n:ℝ) ≤ 3 * b := by
      have heq : ‖f (n + 2*j)‖ / (n:ℝ)
          = (‖f (n + 2*j)‖ / ((n + 2*j : ℕ) : ℝ)) * (((n + 2*j : ℕ) : ℝ) / (n:ℝ)) := by
        field_simp
      rw [heq, hb]
      have hc : ((n + 2*j : ℕ) : ℝ) / (n:ℝ) ≤ 3 := by
        rw [div_le_iff₀ hnR]; linarith
      have hbn : 0 ≤ ‖f (n + 2*j)‖ / ((n + 2*j : ℕ) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hc hbn]
    have h3 : (‖f n‖ + ‖f (n + 2*j)‖) / (n:ℝ) = A + ‖f (n + 2*j)‖/(n:ℝ) := by
      rw [hA, add_div]
    have hAd : d ≤ 3*b + A := by linarith
    have hbc : (0:ℝ) ≤ 3*b + A := by linarith
    exact sq_le_sq_of_le_rev hd0 hb0 hbc hAd
  have hsum := sum_le_sum hkey
  have hsum18 : (∑ j ∈ range (H+1), 18 * (‖f (n + 2*j)‖ / ((n + 2*j : ℕ) : ℝ))^2)
      = 18 * Sa := by rw [hSa, mul_sum]
  have hsum2 : (∑ j ∈ range (H+1), 2 * A^2) = ((H+1 : ℕ) : ℝ) * (2 * A^2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, hsum18, hsum2] at hsum
  have hcast1 : ((H+1 : ℕ) : ℝ) = (H:ℝ) + 1 := by push_cast; ring
  rw [hcast1] at hsum
  rw [Df, meanf, ← hSd, ← hSa]
  have hH1' : (0:ℝ) < (H:ℝ) + 1 := by positivity
  rw [show 18 * (Sa / ((H:ℝ) + 1)) + 2 * A^2
      = (18 * Sa + ((H:ℝ) + 1) * (2 * A^2)) / ((H:ℝ) + 1) by field_simp]
  field_simp
  nlinarith [hsum]

end B13Anchored
