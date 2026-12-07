import ResearchSupport.Numerics.PsiBethe

/-- Cut `L-goldbach-cut-6f90adf3986f360fc2f1a9b0` (3,280 points).

Frozen statement (from the lease receipt):

  ∀ x1 : ℝ, 10^12 ≤ x1 → x1 ≤ 10^13 → |Chebyshev.psi x1 - x1| ≤ 0.94 * Real.sqrt x1

This is Buethe 2018 Theorem 2(a) (`|psi(x) - x| <= 0.94 sqrt x` for `11 < x <= 10^19`),
exposed by the trusted-numerics module `ResearchSupport.Numerics.PsiBethe` as
`psi_error_bound_094_full` (PR #8253, head 70cf506de16da5765aedaab1a3ae81d41e8d7690,
which also whitelists `psi_error_bound_094_small` in `CheckLemma.allowedAxioms`).

Staged by `wufanghan703-commits`, 2026-12-07. Claim/submit only after PR #8253 is
merged into `main` and the module appears in the verified-imports index; at that
point the whole task is this one application.
-/
theorem Task6f90adf3986f360fc2f1a9b0 :
    ∀ x1 : ℝ, (10 : ℝ) ^ (12 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (13 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ (0.94 : ℝ) * Real.sqrt x1 := by
  intro x hx1 hx2
  have h11 : (11 : ℝ) < x := by
    have : (11 : ℝ) < (10 : ℝ) ^ (12 : ℕ) := by norm_num
    linarith
  have h19 : x ≤ (10 : ℝ) ^ (19 : ℕ) := by
    have : (10 : ℝ) ^ (13 : ℕ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  exact ResearchSupport.Numerics.psi_error_bound_094_full x h11 h19