import Conjectures.Goldbach.B13Defs

/-!
# B13：指标集基数界（第一层）

- `card_Ioc_le`：`#(Ioc a b) ≤ b`。
- `card_Icc_le`：`#(Icc 1 n) ≤ n+1`。
- `card_X_le`：`#(X n) ≤ B₁ n * (n+1)`（`X n ⊆ Ioc (U n) (B₁ n) ×ˢ Icc 1 n`）。

`Y`/`Z`/`longLow`/`longHigh` 的界在后续文件（需要 `card_sigma` 的显式记账）。
这些是显式多项式界，远非 o(n)，用于记账与后续拆分。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

/-- `Ioc a b` 的基数不超过 `b`（元素都 `< b`）。 -/
theorem card_Ioc_le (a b : ℕ) : (Finset.Ioc a b).card ≤ b + 1 := by
  have hsub : Finset.Ioc a b ⊆ Finset.range (b + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hx).2)
  calc (Finset.Ioc a b).card ≤ (Finset.range (b + 1)).card := Finset.card_le_card hsub
    _ = b + 1 := Finset.card_range (b + 1)

/-- `Icc 1 n` 的基数不超过 `n + 1`。 -/
theorem card_Icc_le (n : ℕ) : (Finset.Icc 1 n).card ≤ n + 1 := by
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hx).2)
  calc (Finset.Icc 1 n).card ≤ (Finset.range (n + 1)).card := Finset.card_le_card hsub
    _ = n + 1 := Finset.card_range (n + 1)

/-- `X n` 的基数界。 -/
theorem card_X_le (n : ℕ) : (X n).card ≤ (B₁ n + 1) * (n + 1) := by
  unfold X
  have hsub : (((Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n).filter (fun i => Lcap n < u i)).filter
      (fun i => u i ≤ n)) ⊆ Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  calc (((Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n).filter (fun i => Lcap n < u i)).filter
      (fun i => u i ≤ n)).card
      ≤ (Finset.Ioc (U n) (B₁ n) ×ˢ Finset.Icc 1 n).card := Finset.card_le_card hsub
    _ = (Finset.Ioc (U n) (B₁ n)).card * (Finset.Icc 1 n).card := Finset.card_product _ _
    _ ≤ (B₁ n + 1) * (n + 1) := Nat.mul_le_mul (card_Ioc_le _ _) (card_Icc_le n)

end B13
