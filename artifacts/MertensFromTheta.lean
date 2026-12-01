import Mathlib
import Conjectures.Goldbach.MertensAbelBridge

/-!
# Mertens 倒数和的归约：由 θ 的相对误差界推出误差项

任务台已验收的 `Conjectures.Goldbach.MertensAbelBridge` 给出（`θ` 为素数对数和）：

`|Σ_{x₀<p≤x} 1/p - (log log x - log log x₀)| ≤ E x/(x log x) + E x₀/(x₀ log x₀) + ∫_{x₀}^{x} E t (log t+1)/(t² (log t)²) dt`

本文件在 Lean 4.36.0 + Mathlib（任务台锁定版本）下：

1. 证明 Abel 核的精确积分 `∫_{a}^{b} (log t+1)/(t (log t)²) dt = (log log b - 1/log b) - (log log a - 1/log a)`；
2. 取 `E t = c * t`（即相对误差界 `|θ t - t| ≤ c * t`），把桥的结论化成
   `|Σ_{x₀<p≤x} 1/p - (log log x - log log x₀)| ≤ 2 c / log x₀`

这正对应 Mertens 中段/尾段任务要求的形式：任务台自己的 `theta_error_abs_le`
（`|θ t - t| ≤ 9e-7 * t / log t`）只对 `log t ≥ 3000` 成立，而中段是 `[e^10, 10^12]`；
本文件把"还差哪一步"变成一条可复用的形式化引理。
-/

noncomputable section

open MeasureTheory
open scoped Interval

namespace MertensFromTheta

/-- 原函数 `log log t - 1/log t` 的导数是 Abel 核 `(log t+1)/(t (log t)²)`。 -/
theorem hasDerivAt_primitive {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun y : ℝ => Real.log (Real.log y) - (Real.log y)⁻¹)
      ((Real.log t + 1) / (t * (Real.log t) ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t ≠ 1 := by linarith
  have htneg : t ≠ -1 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hA : HasDerivAt (fun y : ℝ => Real.log (Real.log y)) (t⁻¹ / Real.log t) t :=
    Real.hasDerivAt_log_log ht0 ht1 htneg
  have hB : HasDerivAt (fun y : ℝ => (Real.log y)⁻¹) (-(t⁻¹) / (Real.log t) ^ 2) t :=
    (Real.hasDerivAt_log ht0).inv hlog
  have h := hA.sub hB
  convert h using 1
  field_simp
  ring

/-- Abel 核的精确积分。 -/
theorem integral_integrand {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (Real.log t + 1) / (t * (Real.log t) ^ 2) =
      (Real.log (Real.log b) - 1 / Real.log b) -
        (Real.log (Real.log a) - 1 / Real.log a) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.log (Real.log t) - (Real.log t)⁻¹)
      (Set.Icc a b) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : ContinuousAt (fun s : ℝ => Real.log (Real.log s)) t :=
      (Real.continuousAt_log hlog).comp (Real.continuousAt_log ht0)
    have h2 : ContinuousAt (fun s : ℝ => (Real.log s)⁻¹) t :=
      (Real.continuousAt_log ht0).inv₀ hlog
    exact (h1.sub h2).continuousWithinAt
  have hcont' : ContinuousOn (fun t : ℝ => (Real.log t + 1) / (t * (Real.log t) ^ 2))
      (Set.Icc a b) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hnum : ContinuousAt (fun s : ℝ => Real.log s + 1) t :=
      (Real.continuousAt_log ht0).add continuousAt_const
    have hden : ContinuousAt (fun s : ℝ => s * (Real.log s) ^ 2) t :=
      continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)
    exact (hnum.div hden (mul_ne_zero ht0 (pow_ne_zero 2 hlog))).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun y : ℝ => Real.log (Real.log y) - (Real.log y)⁻¹)
        ((Real.log t + 1) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    exact hasDerivAt_primitive (lt_of_lt_of_le ha (le_of_lt ht.1))
  have hint : IntervalIntegrable
      (fun t : ℝ => (Real.log t + 1) / (t * (Real.log t) ^ 2)) volume a b :=
    hcont'.intervalIntegrable_of_Icc hab
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint
  simpa [one_div] using hl

/-- 常数倍的核积分。 -/
theorem integral_const_mul_integrand {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, c * ((Real.log t + 1) / (t * (Real.log t) ^ 2)) =
      c * ((Real.log (Real.log b) - 1 / Real.log b) -
        (Real.log (Real.log a) - 1 / Real.log a)) := by
  rw [intervalIntegral.integral_const_mul, integral_integrand ha hab]

/-- `E t = c * t` 的连续性与积分置换。 -/
theorem continuousOn_E {a b c : ℝ} :
    ContinuousOn (fun t : ℝ => c * t) (Set.Icc a b) :=
  continuousOn_const.mul continuousOn_id

/-- 把 `E t = c * t` 代入桥的积分项。 -/
theorem integral_E_kernel {a b c : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, (c * t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
      c * ((Real.log (Real.log b) - 1 / Real.log b) -
        (Real.log (Real.log a) - 1 / Real.log a)) := by
  have hab1 : 1 < a := by linarith
  rw [← integral_const_mul_integrand (a := a) (b := b) (c := c) hab1 hab]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht2 : 2 ≤ t := ha.trans (by rw [Set.uIcc_of_le hab] at ht; exact ht.1)
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp

/-- **归约定理**（`E t = c * t` 即相对误差界）： -/
theorem mertens_reciprocal_sum_bound {x₀ x c : ℝ} (hx₀ : 2 ≤ x₀) (hxx : x₀ ≤ x)
    (hθ : ∀ t ∈ Set.Icc x₀ x,
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ c * t) :
    |(∑ p ∈ (Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) - Real.log (Real.log x₀))| ≤
      c / Real.log x + c / Real.log x₀ +
        c * ((Real.log (Real.log x) - 1 / Real.log x) -
          (Real.log (Real.log x₀) - 1 / Real.log x₀)) := by
  have hbridge := Conjectures.Goldbach.MertensAbelBridge x₀ x
    (fun t : ℝ => c * t) hx₀ hxx (continuousOn_E (c := c)) hθ
  have hx0 : x ≠ 0 := by linarith
  have hx1 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hx00 : x₀ ≠ 0 := by linarith
  have hx01 : Real.log x₀ ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hEx : (c * x) / (x * Real.log x) = c / Real.log x := by
    field_simp
  have hEx₀ : (c * x₀) / (x₀ * Real.log x₀) = c / Real.log x₀ := by
    field_simp
  have hint := integral_E_kernel (a := x₀) (b := x) (c := c) hx₀ hxx
  rw [hEx, hEx₀, hint] at hbridge
  exact hbridge

end MertensFromTheta
