# Staged cut: `L-goldbach-cut-6f90adf3986f360fc2f1a9b0` (3,280 pts)

Frozen statement: `∀ x1 : ℝ, 10^12 ≤ x1 → x1 ≤ 10^13 → |ψ(x1) − x1| ≤ 0.94 √x1`.

## Status (2026-12-07)

Blocked on PR #8253 (`feat(numerics): trusted Buethe 2(a) psi input (unblocks the 0.94 family)`,
head `70cf506de16da5765aedaab1a3ae81d41e8d7690`, state OPEN as of 10:10).

PR #8253 adds `ResearchSupport/Numerics/PsiBethe.lean` with

```
psi_error_bound_094_full (x) (h11 : 11 < x) (h19 : x ≤ 10^19) : |ψ x − x| ≤ 0.94 √x
```

and extends `CheckLemma.allowedAxioms` with `ResearchSupport.Numerics.psi_error_bound_094_small`
(the small-range half, obtained in Buethe 2018 by finite verification).

So after merge the whole cut is one application. Proof staged in
`artifacts/cuts/Task6f90adf3986f360fc2f1a9b0.lean`.

## Why the earlier route failed

Without the trusted table, the explicit formula needs `T ≈ √x log²x` (≈ 3·10⁹ zeros at
x = 10^13, ~10 GB of tables), far outside the 2 MiB / 20 min kernel limits. The point of
#8253 is precisely to replace that with a finite printed table.