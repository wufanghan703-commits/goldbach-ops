import Conjectures.Goldbach.B13Scale

/-!
# B13：指标集 `Y`、`Z` 的基数界

`Y n` 是 `b` 上的 sigma（纤维是 `Icc 1 (min (U n) (n/b))`），`Z n` 是 `d` 上的 sigma
（纤维是 `Ioc … ×ˢ Icc 1 n`，再按 `vh ≤ n` 过滤）。逐纤维用 `card_Icc_le`/`card_Ioc_le`，
外层用 `Finset.card_sigma` 得到多项式界。
-/

noncomputable section
open scoped BigOperators
open Finset

namespace B13

theorem card_Y_le (n : ℕ) : (Y n).card ≤ (K n + 1) * (U n + 1) := by
  unfold Y
  rw [Finset.card_sigma]
  calc ∑ b ∈ Finset.Ioc (U n) (min n (K n)), (Finset.Icc 1 (min (U n) (n / b))).card
      ≤ ∑ _b ∈ Finset.Ioc (U n) (min n (K n)), (U n + 1) := by
        apply Finset.sum_le_sum
        intro b hb
        calc (Finset.Icc 1 (min (U n) (n / b))).card ≤ min (U n) (n / b) + 1 := card_Icc_le _
          _ ≤ U n + 1 := by
              have h : min (U n) (n / b) ≤ U n := Nat.min_le_left _ _
              omega
    _ = (Finset.Ioc (U n) (min n (K n))).card * (U n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ (K n + 1) * (U n + 1) := by
        apply Nat.mul_le_mul_right
        calc (Finset.Ioc (U n) (min n (K n))).card ≤ min n (K n) + 1 := card_Ioc_le _ _
          _ ≤ K n + 1 := by
              have h : min n (K n) ≤ K n := Nat.min_le_right _ _
              omega

theorem card_Z_le (n : ℕ) : (Z n).card ≤ (U n + 1) * ((split n + 1) * (n + 1)) := by
  unfold Z
  refine le_trans (Finset.card_filter_le _ _) ?_
  rw [Finset.card_sigma]
  calc ∑ d ∈ Finset.Icc 1 (U n),
        (Finset.Ioc (B₂ n / d) (min (split n / d) (n / (K n + 1) / d)) ×ˢ Finset.Icc 1 n).card
      ≤ ∑ _d ∈ Finset.Icc 1 (U n), ((split n + 1) * (n + 1)) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Finset.card_product]
        apply Nat.mul_le_mul
        · calc (Finset.Ioc (B₂ n / d) (min (split n / d) (n / (K n + 1) / d))).card
              ≤ min (split n / d) (n / (K n + 1) / d) + 1 := card_Ioc_le _ _
            _ ≤ split n + 1 := by
                have h1 : min (split n / d) (n / (K n + 1) / d) ≤ split n / d :=
                  Nat.min_le_left _ _
                have h2 : split n / d ≤ split n := Nat.div_le_self _ _
                omega
        · exact card_Icc_le n
    _ = (Finset.Icc 1 (U n)).card * ((split n + 1) * (n + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ ≤ (U n + 1) * ((split n + 1) * (n + 1)) := by
        apply Nat.mul_le_mul_right
        exact card_Icc_le (U n)

end B13
