import Mathlib

/-!
# Reduction for `L-goldbach-cut-1bf54398bd03ed7c0822bb8a`

Frozen desk statement: for `q ∈ {14,16}` and `x ≥ 8·10⁹`,
`|ψ(x;q,a) − x/φ(q)| ≤ x/(840 log x)`.

The statement splits at `x = 10^12`:

* tail `x > 10^12` — available on the desk (Tasks e4ac785c / da667fd7, one-sided
  forms combining to the two-sided bound for `q ≤ 30`);
* band `8·10⁹ ≤ x ≤ 10^12` — **absent** from the repository and not derivable
  from the published Tasks (whose `q`-range is ≤ 10 and `x`-range is at most
  `[8·10⁹, 10^10]`).

This file isolates exactly that gap: the desk statement follows from the band
hypothesis and the tail hypothesis.
-/

namespace Cut1bf54398

/-- `ψ(x; q, a) = Σ_{n < x+1, n % q = a % q} Λ(n)`. -/
noncomputable def psiAP (x q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (x + 1)).filter (fun n => n % q = a % q),
    ArithmeticFunction.vonMangoldt n

/-- The desk statement follows from its restriction to `x ≤ 10^12` together with
the tail `10^12 < x`.  The only case analysis is the range split itself. -/
theorem of_band_and_tail
    (hband : ∀ (x1 x2 x3 : ℕ), 3 ≤ x1 → x1 ≤ 105 → x1 ≤ 30 → Even x1 → 10 < x1 →
      x1 ≤ 20 → x1 ≤ 16 → 12 < x1 → x2 < x1 → x2.Coprime x1 → 8000000000 ≤ x3 →
      x3 ≤ 10 ^ 12 →
      |psiAP x3 x1 x2 - (x3 : ℝ) / (x1.totient : ℝ)| ≤
        (x3 : ℝ) / ((840 : ℝ) * Real.log (x3 : ℝ)))
    (htail : ∀ (x1 x2 x3 : ℕ), 3 ≤ x1 → x1 ≤ 105 → x1 ≤ 30 → Even x1 → 10 < x1 →
      x1 ≤ 20 → x1 ≤ 16 → 12 < x1 → x2 < x1 → x2.Coprime x1 → 10 ^ 12 < x3 →
      |psiAP x3 x1 x2 - (x3 : ℝ) / (x1.totient : ℝ)| ≤
        (x3 : ℝ) / ((840 : ℝ) * Real.log (x3 : ℝ))) :
    ∀ (x1 x2 x3 : ℕ), 3 ≤ x1 → x1 ≤ 105 → x1 ≤ 30 → Even x1 → 10 < x1 →
      x1 ≤ 20 → x1 ≤ 16 → 12 < x1 → x2 < x1 → x2.Coprime x1 → 8000000000 ≤ x3 →
      |psiAP x3 x1 x2 - (x3 : ℝ) / (x1.totient : ℝ)| ≤
        (x3 : ℝ) / ((840 : ℝ) * Real.log (x3 : ℝ)) := by
  intro x1 x2 x3 h3 h105 h30 he h10 h20 h16 h12 hx2 hcop h8
  by_cases h : x3 ≤ 10 ^ 12
  · exact hband x1 x2 x3 h3 h105 h30 he h10 h20 h16 h12 hx2 hcop h8 h
  · exact htail x1 x2 x3 h3 h105 h30 he h10 h20 h16 h12 hx2 hcop (not_le.mp h)

end Cut1bf54398
