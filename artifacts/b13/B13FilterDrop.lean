import Conjectures.Goldbach.B13TopDefs

namespace B13D

/-- If `p` divides both `h` and `n` while `gcd h n` is below the `n^{1/128}` cut,
then `p` must be below that cut too. Contrapositive form used to drop the
`¬ p ∣ n` filter from `longLow` inside `farCount`. -/
lemma not_dvd_of_gcd_bound {n h p : ℕ} (_hp : p.Prime) (hn : 0 < n)
    (hgt : ⌊(n:ℝ)^(1/128:ℝ)⌋₊ < p) (hph : p ∣ h)
    (hbound : Nat.gcd h n ≤ ⌊(n:ℝ)^(1/128:ℝ)⌋₊) : ¬ p ∣ n := by
  intro hpn
  have hgcd : p ∣ Nat.gcd h n := Nat.dvd_gcd hph hpn
  have hpos : 0 < Nat.gcd h n := Nat.gcd_pos_of_pos_right h hn
  have hle : p ≤ Nat.gcd h n := Nat.le_of_dvd hpos hgcd
  omega

end B13D
