import Mathlib

/-!
# b13: how the row set `X n` drifts when `n` grows

`X n` is the set of pairs `(a,b)` used by the frozen residual:

* `a ∈ (U n, B1 n]` and `b ∈ [1, n]`;
* `Lcap n < a*b ≤ n`.

All three bounds are monotone in `n`. Moving from `n` to `n+2j` therefore only
loses rows that fall below the new lower bounds (`a ≤ U (n+2j)` or
`a*b ≤ Lcap (n+2j)`) and only gains rows above the old upper bounds
(`a > B1 n` or `a*b > n`). This file records both implications; they are the
structural form of the measured drift (`|X n Δ X (n+2j)| ≈ 6.2 j`).

Note: the proofs use projections rather than `obtain`, because `obtain` on a
dependent conjunction reverts the numeric argument (`n` becomes an inaccessible
pattern variable).
-/

open Finset

namespace B13XDrift

/-- Membership predicate spelling of `X n`. -/
def InX (U B1 Lcap : ℕ → ℕ) (n : ℕ) (i : ℕ × ℕ) : Prop :=
  U n < i.1 ∧ i.1 ≤ B1 n ∧ (1 ≤ i.2 ∧ i.2 ≤ n) ∧ (Lcap n < i.1 * i.2 ∧ i.1 * i.2 ≤ n)

/-- The `X` row set of the frozen statement. -/
def Xf (U B1 Lcap : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ioc (U n) (B1 n) ×ˢ Finset.Icc 1 n).filter
      (fun i => Lcap n < i.1 * i.2)).filter (fun i => i.1 * i.2 ≤ n)

theorem mem_Xf_iff (U B1 Lcap : ℕ → ℕ) (n : ℕ) (i : ℕ × ℕ) :
    i ∈ Xf U B1 Lcap n ↔ InX U B1 Lcap n i := by
  simp only [Xf, InX, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Icc]
  tauto

/-- Rows lost when `n` grows fall below one of the new lower bounds. -/
theorem InX_drift_left {U B1 Lcap : ℕ → ℕ} (hU : Monotone U) (hB1 : Monotone B1)
    (hL : Monotone Lcap) (n j : ℕ) (i : ℕ × ℕ) (h : InX U B1 Lcap n i) :
    InX U B1 Lcap (n + 2 * j) i ∨ i.1 ≤ U (n + 2 * j) ∨ i.1 * i.2 ≤ Lcap (n + 2 * j) := by
  have hUa : U n < i.1 := h.1
  have hBa : i.1 ≤ B1 n := h.2.1
  have hb1 : 1 ≤ i.2 := h.2.2.1.1
  have hb2 : i.2 ≤ n := h.2.2.1.2
  have hLc : Lcap n < i.1 * i.2 := h.2.2.2.1
  have hle : i.1 * i.2 ≤ n := h.2.2.2.2
  by_cases h1 : i.1 ≤ U (n + 2 * j)
  · exact Or.inr (Or.inl h1)
  by_cases h2 : i.1 * i.2 ≤ Lcap (n + 2 * j)
  · exact Or.inr (Or.inr h2)
  exact Or.inl ⟨lt_of_not_ge h1, le_trans hBa (hB1 (by omega)), ⟨hb1, by omega⟩,
    ⟨lt_of_not_ge h2, by omega⟩⟩

/-- Rows gained when `n` grows sit above one of the old upper bounds. -/
theorem InX_drift_right {U B1 Lcap : ℕ → ℕ} (hU : Monotone U) (hB1 : Monotone B1)
    (hL : Monotone Lcap) (n j : ℕ) (i : ℕ × ℕ) (h : InX U B1 Lcap (n + 2 * j) i) :
    InX U B1 Lcap n i ∨ B1 n < i.1 ∨ n < i.1 * i.2 := by
  have hUa : U (n + 2 * j) < i.1 := h.1
  have hb1 : 1 ≤ i.2 := h.2.2.1.1
  have hb2 : i.2 ≤ n + 2 * j := h.2.2.1.2
  have hLc : Lcap (n + 2 * j) < i.1 * i.2 := h.2.2.2.1
  have hle : i.1 * i.2 ≤ n + 2 * j := h.2.2.2.2
  by_cases h1 : B1 n < i.1
  · exact Or.inr (Or.inl h1)
  by_cases h2 : n < i.1 * i.2
  · exact Or.inr (Or.inr h2)
  refine Or.inl ⟨lt_of_le_of_lt (hU (by omega)) hUa, le_of_not_gt h1,
    ⟨hb1, le_of_not_gt (fun hb => h2 (lt_of_lt_of_le hb (Nat.le_mul_of_pos_left i.2 (by omega))))⟩,
    ⟨lt_of_le_of_lt (hL (by omega)) hLc, le_of_not_gt h2⟩⟩

end B13XDrift
