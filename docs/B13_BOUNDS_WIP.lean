import Conjectures.Goldbach.B13Defs
import Conjectures.Goldbach.B13CountApply

/-!
# B13：主项 / 截断项的实数—复数界

`farCount` 的被加项是 `C n g h − gcd·n/(g·h)`（见 `B13Defs.lean:164`）。
这些引理把该差值的复范数归到实数的“截断计数 + 主项”上。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- 两个非负实数的差的复范数不超过它们的和。 -/
theorem norm_real_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖(x : ℂ) - (y : ℂ)‖ ≤ x + y := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `C` 作为实数是非负的。 -/
theorem C_nonneg (n g h : ℕ) : (0 : ℝ) ≤ (C n g h : ℝ) := by
  exact_mod_cast Nat.zero_le _

/-- `farCount` 的主项 `gcd·n/(g·h)` 非负（`g, h > 0`）。 -/
theorem main_nonneg {n g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    (0 : ℝ) ≤ (Nat.gcd g h : ℝ) * (n : ℝ) / ((g : ℝ) * (h : ℝ)) := by
  have hgd : (0 : ℝ) ≤ (Nat.gcd g h : ℝ) := by exact_mod_cast Nat.zero_le _
  have hn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
  have hgr : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hhr : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hnum : (0 : ℝ) ≤ (Nat.gcd g h : ℝ) * (n : ℝ) := mul_nonneg hgd hn
  have hden : (0 : ℝ) < (g : ℝ) * (h : ℝ) := mul_pos hgr hhr
  exact div_nonneg hnum (le_of_lt hden)

/-- `farCount` 单项（`C − 主项`）的复范数界：`‖C − 主项‖ ≤ C + 主项`。 -/
theorem norm_far_term_le {n g h : ℕ} (hg : 0 < g) (hh : 0 < h) :
    ‖(C n g h : ℂ) - ((Nat.gcd g h : ℝ) * (n : ℝ) / ((g : ℝ) * (h : ℝ)) : ℂ)‖ ≤
      (C n g h : ℝ) + (Nat.gcd g h : ℝ) * (n : ℝ) / ((g : ℝ) * (h : ℝ)) :=
  norm_real_sub_le (C_nonneg n g h) (main_nonneg hg hh)

end B13
