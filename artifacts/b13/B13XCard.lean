import Mathlib
import Conjectures.Goldbach.B13XDrift

/-!
# b13: a size bound for the row set `X n`

`X n` consists of rows `(a,b)` with `a > U n`, `a ≤ B1 n`, `1 ≤ b ≤ n` and
`Lcap n < a*b ≤ n`.  Since `a > U n` forces `b ≤ n/(U n + 1)`, the whole set
sits in a box of size `(B1 n − U n) · (n/(U n + 1))`, which is the first
quantitative input for the drift estimate `|X n Δ X (n+2j)| = O(j log n + n^{1/4})`.
-/

open Finset

namespace B13XDrift

theorem card_Xf_le {U B1 Lcap : ℕ → ℕ} (hB : ∀ n, U n ≤ B1 n) (n : ℕ) :
    (Xf U B1 Lcap n).card ≤ (B1 n - U n) * (n / (U n + 1)) := by
  have hsub : Xf U B1 Lcap n ⊆
      Finset.Icc (U n + 1) (B1 n) ×ˢ Finset.Icc 1 (n / (U n + 1)) := by
    intro i hi
    rw [mem_Xf_iff] at hi
    have hUa : U n < i.1 := hi.1
    have hBa : i.1 ≤ B1 n := hi.2.1
    have hb1 : 1 ≤ i.2 := hi.2.2.1.1
    have hle : i.1 * i.2 ≤ n := hi.2.2.2.2
    have ha : U n + 1 ≤ i.1 := by omega
    have hbi : i.2 ≤ n / i.1 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [Nat.mul_comm]
      exact hle
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha, hBa⟩,
        Finset.mem_Icc.mpr ⟨hb1, le_trans hbi (Nat.div_le_div_left ha (by omega))⟩⟩
  calc (Xf U B1 Lcap n).card
      ≤ (Finset.Icc (U n + 1) (B1 n) ×ˢ Finset.Icc 1 (n / (U n + 1))).card :=
        Finset.card_le_card hsub
    _ = (B1 n - U n) * (n / (U n + 1)) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_add_right,
          Nat.add_sub_cancel]

end B13XDrift
