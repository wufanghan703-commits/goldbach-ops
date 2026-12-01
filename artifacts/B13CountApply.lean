import Conjectures.Goldbach.B13Defs
import Conjectures.Goldbach.B13Count

/-!
# B13-S3a：计数上界落到冻结语句的实数主项

`B13.C n g h` 是 `farCount` 里的除数计数点集（含 `edge n` 截断）。它是
`B13Count.divSet n g h` 的子集，因此 `C n g h ≤ n / lcm(g,h) + 1`。
又因 `gcd(g,h)·lcm(g,h) = g·h`，实数主项 `gcd(g,h)·n/(g·h)` 恰等于 `n / lcm(g,h)`，
所以 `farCount` 的逐项误差 `C n g h − gcd·n/(gh) ≤ 1`。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- 冻结语句里的 `C` 是 `B13Count.divSet` 的子集。 -/
theorem C_subset_divSet (n g h : ℕ) :
    (Finset.Icc 1 (n - 1)).filter
        (fun t => g ∣ t ∧ h ∣ n - t ∧ edge n < t ∧ edge n < n - t) ⊆
      B13Count.divSet n g h := by
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  rw [B13Count.mem_divSet]
  exact ⟨ht.1.1, ht.1.2, ht.2.1, ht.2.2.1⟩

/-- `C` 的计数上界：主项 `gcd·n/(gh) = n/lcm(g,h)` 加 1。 -/
theorem C_le (n g h : ℕ) (hg : 0 < g) (hh : 0 < h) :
    C n g h ≤ n / Nat.lcm g h + 1 := by
  unfold C
  exact le_trans (Finset.card_le_card (C_subset_divSet n g h)) (B13Count.card_divSet_le n g h hg hh)

/-- `gcd(g,h)·lcm(g,h) = g·h`（实数形式）。 -/
theorem gcd_mul_lcm_cast (g h : ℕ) :
    (Nat.gcd g h : ℝ) * (Nat.lcm g h : ℝ) = (g : ℝ) * (h : ℝ) := by
  have h := Nat.gcd_mul_lcm g h
  exact_mod_cast h

/-- 实数主项恒等式：`gcd(g,h)·n/(g·h) = n/lcm(g,h)`。 -/
theorem gcd_mul_div_eq (n g h : ℕ) (hg : 0 < g) (hh : 0 < h) :
    (Nat.gcd g h : ℝ) * (n : ℝ) / ((g : ℝ) * (h : ℝ)) = (n : ℝ) / (Nat.lcm g h : ℝ) := by
  have hgl := gcd_mul_lcm_cast g h
  have hl : (0 : ℝ) < (Nat.lcm g h : ℝ) := by exact_mod_cast Nat.lcm_pos hg hh
  have hg' : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hh' : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hgh : (0 : ℝ) < (g : ℝ) * (h : ℝ) := by positivity
  rw [← hgl]
  field_simp

/-- **S3a 逐点上界**（冻结语句用的实数形式）：
`C n g h − gcd(g,h)·n/(g·h) ≤ 1`。 -/
theorem C_sub_main_le_one (n g h : ℕ) (hg : 0 < g) (hh : 0 < h) :
    (C n g h : ℝ) - (Nat.gcd g h : ℝ) * (n : ℝ) / ((g : ℝ) * (h : ℝ)) ≤ 1 := by
  have hC := C_le n g h hg hh
  have hmain := gcd_mul_div_eq n g h hg hh
  have hl : (0 : ℝ) < (Nat.lcm g h : ℝ) := by exact_mod_cast Nat.lcm_pos hg hh
  have hcast : ((n / Nat.lcm g h : ℕ) : ℝ) ≤ (n : ℝ) / (Nat.lcm g h : ℝ) := Nat.cast_div_le
  have hC' : (C n g h : ℝ) ≤ ((n / Nat.lcm g h : ℕ) : ℝ) + 1 := by exact_mod_cast hC
  rw [hmain]
  linarith

end B13
