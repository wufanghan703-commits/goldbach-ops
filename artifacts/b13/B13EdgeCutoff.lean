import Mathlib

/-!
# The `edge` cutoff in the frozen b13 statement

The frozen statement counts, for `C n g h`, only `t ∈ [1, n-1]` with
`edge n < t ∧ edge n < n - t`, where `edge n = ⌊n^(63/64)⌋`.

Hence as soon as `n ≤ 2 * edge n` (which holds for every `n ≤ 2^64`), the
count is zero: both `edge n < t` and `edge n < n - t` cannot hold at once.
-/

namespace B13EdgeCutoff

open Finset

noncomputable section

/-- The edge cutoff `⌊n^(63/64)⌋` of the frozen b13 statement. -/
def edge (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (63 / 64 : ℝ)⌋₊

/-- If `n ≤ 2 * edge n` then no `t ≤ n` satisfies both `edge n < t` and
`edge n < n - t`. -/
theorem not_edge_lt_and (n t : ℕ) (hge : n ≤ 2 * edge n) (ht : t ≤ n) :
    ¬ (edge n < t ∧ edge n < n - t) := by
  rintro ⟨h1, h2⟩
  have hsum : t + (n - t) = n := Nat.add_sub_of_le ht
  have h2' : 2 * edge n < t + (n - t) := by omega
  omega

/-- In the range `n ≤ 2 * edge n` the counting expression `C n g h` of the
frozen statement is exactly zero. -/
theorem C_eq_zero_of_two_edge_ge (n g h : ℕ) (hge : n ≤ 2 * edge n) :
    ((Finset.Icc 1 (n - 1)).filter
        (fun t => g ∣ t ∧ h ∣ (n - t) ∧ edge n < t ∧ edge n < n - t)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht hc
  have ht_le : t ≤ n := by
    have := Finset.mem_Icc.mp ht
    omega
  exact not_edge_lt_and n t hge ht_le ⟨hc.2.2.1, hc.2.2.2⟩

end

end B13EdgeCutoff
