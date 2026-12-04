import Conjectures.Goldbach.B13FilterDrop

namespace B13D

/-- The `n^{1/128}` bound on `gcd h n` is a conjunct of `lowKept`. -/
lemma gcd_bound_of_lowKept {n g h : ℕ} (hk : lowKept n g h) :
    Nat.gcd h n ≤ ⌊(n:ℝ)^(1/128:ℝ)⌋₊ := hk.2.2.1.1.2.2.2

/-- `⌊n^{1/128}⌋ ≤ U n` for `n ≥ 1` (since `1/128 ≤ 1/16`). -/
lemma floor_1128_le_U {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n:ℝ)^(1/128:ℝ)⌋₊ ≤ U n := by
  unfold U
  apply Nat.floor_mono
  have h1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

end B13D
