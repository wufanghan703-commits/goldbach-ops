# Bender two-irreducibles: the n = 2 slice (kernel verified)

Task: `L-goldbach-bender-two-irreducibles` (60 pts, 2026-12-07).

File `artifacts/bender/BenderN2.lean` is a standalone, Mathlib-only Lean 4.36.0
fragment (no `sorry`, no axioms) that proves:

- `BenderN2.bender_two`:
  for every prime `q ≠ 2` and every monic `f : (ZMod q)[X]` with `f.natDegree = 2`,
  there are `g h : (ZMod q)[X]` with
  `g.Monic ∧ Irreducible g ∧ g.natDegree = 2 ∧ h.Monic ∧ Irreducible h ∧
   h.natDegree = 1 ∧ f = g + h`.
- `BenderN2.bender_two_statement`:
  the `n = 2` slice of the frozen task statement with `Q = 0` (i.e. it holds for
  all odd primes).

Proof idea: write `f = X^2 + C b X + C c`. Pick a non-square `y` in `ZMod q`
(`FiniteField.exists_nonsquare`), set `v = ((b-1)^2 - y) / 4`, `g = X^2 + (b-1)X + v`,
`h = X + (c - v)`. Then `g` has no root (a root would make `y = (2x+b-1)^2` a square),
and `f = g + h` by coefficients.

Verified locally with the locked toolchain:
`lake env lean artifacts/bender/BenderN2.lean` -> exit 0 (warnings only).

What is *not* proved here: the general `n` statement (that is research-level and is
not claimed). This artifact is a verified partial result and a template for the
frozen statement's `n = 2` quantifier.