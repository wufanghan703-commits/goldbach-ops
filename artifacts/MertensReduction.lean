import Mathlib

/-!
# Mertens 归约第一步：Abel 核的精确积分

`Conjectures.Goldbach.MertensAbelBridge`（任务台已验收）给出：若在 `[x₀, x]` 上
`|θ t - t| ≤ E t`，则

`|Σ_{x₀<p≤x} 1/p - (log log x - log log x₀)| ≤ E x/(x log x) + E x₀/(x₀ log x₀) + ∫_{x₀}^{x} E t (log t + 1)/(t² (log t)²) dt`.

当显式界取相对形式 `E t = c * t / log t` 时，积分项变成
`c * ∫_{x₀}^{x} (log t + 1)/(t (log t)²) dt`，而后者有**精确闭式**
`c * ((log log x - 1/log x) - (log log x₀ - 1/log x₀))`。

本文件在 Lean 4.36.0 + Mathlib（任务台同一锁定版本）下把这最后一步形式化，
是 Mertens 中段/尾段归约里唯一与显式输入无关的解析部分。
-/

noncomputable section

open MeasureTheory
open scoped Interval

namespace MertensReduction

/-- 原函数 `log log t - 1/log t` 的导数正是 Abel 核 `(log t + 1)/(t (log t)²)`。 -/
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

/-- Abel 核在 `[a, b]` 上连续（`1 < a`）。 -/
theorem continuousOn_integrand {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => (Real.log t + 1) / (t * (Real.log t) ^ 2)) (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hnum : ContinuousAt (fun s : ℝ => Real.log s + 1) t :=
    (Real.continuousAt_log ht0).add continuousAt_const
  have hden : ContinuousAt (fun s : ℝ => s * (Real.log s) ^ 2) t :=
    continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)
  exact (hnum.div hden (mul_ne_zero ht0 (pow_ne_zero 2 hlog))).continuousWithinAt

/-- 原函数在 `[a, b]` 上连续（`1 < a`）。 -/
theorem continuousOn_primitive {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun t : ℝ => Real.log (Real.log t) - (Real.log t)⁻¹) (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have h1 : ContinuousAt (fun s : ℝ => Real.log (Real.log s)) t :=
    (Real.continuousAt_log hlog).comp (Real.continuousAt_log ht0)
  have h2 : ContinuousAt (fun s : ℝ => (Real.log s)⁻¹) t :=
    (Real.continuousAt_log ht0).inv₀ hlog
  exact (h1.sub h2).continuousWithinAt

/-- **Abel 核的精确积分**：
`∫_{a}^{b} (log t + 1)/(t (log t)²) dt = (log log b - 1/log b) - (log log a - 1/log a)`。 -/
theorem integral_integrand {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (Real.log t + 1) / (t * (Real.log t) ^ 2) =
      (Real.log (Real.log b) - 1 / Real.log b) -
        (Real.log (Real.log a) - 1 / Real.log a) := by
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun y : ℝ => Real.log (Real.log y) - (Real.log y)⁻¹)
        ((Real.log t + 1) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    exact hasDerivAt_primitive (lt_of_lt_of_le ha (le_of_lt ht.1))
  have hint : IntervalIntegrable
      (fun t : ℝ => (Real.log t + 1) / (t * (Real.log t) ^ 2)) volume a b :=
    (continuousOn_integrand ha).intervalIntegrable_of_Icc hab
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuousOn_primitive ha) hderiv hint
  simpa [one_div] using hl

/-- 常数倍版本，直接对应 `E t = c * t / log t` 时的积分项。 -/
theorem integral_const_mul_integrand {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, c * ((Real.log t + 1) / (t * (Real.log t) ^ 2)) =
      c * ((Real.log (Real.log b) - 1 / Real.log b) -
        (Real.log (Real.log a) - 1 / Real.log a)) := by
  rw [intervalIntegral.integral_const_mul, integral_integrand ha hab]

end MertensReduction
