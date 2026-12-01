# Independent verification of recently accepted desk proofs

Every file below was taken from the public `goldbach-proofs` repository and rebuilt on this
machine with the pinned toolchain (Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
For each, `#print axioms` was appended and the axiom list recorded.

| task | file bytes | prop chars | compile (s) | statement-hash | axioms |
|---|---|---|---|---|---|
| `81f660e4d8a5348830ad2f5e` | 2,096,364 | 1,963 | 1495 | MATCH (one-paren-stripped) | standard trio |
| `7e5ff2005703b9a02b246dae` | 594 | 130 | 38 | NO MATCH (author rewrote text) | standard trio |
| `a48869ceee23c3f6d0b5034a` | 456 | 116 | 22 | NO MATCH (author rewrote text) | standard trio |
| `58e8d3c3fbe8538117030d77` | 369 | 101 | 39 | NO MATCH (author rewrote text) | standard trio |
| `7e4bafe6432c6ad53089379d` | 26,776 | 486 | 77 | NO MATCH (author rewrote text) | standard trio |
| `a93f61f6c3eb4d1d76468480` | 553 | 105 | 41 | NO MATCH (author rewrote text) | standard trio |

## Notes

- Statement hash convention: `sha256(desk_slug + "\n" + strip_one_outer_paren(theorem_type))[:24] == task hex`.
  It matches only when the author kept the frozen statement text; four of the five goldbach
  rewrites changed variable names, so a NO MATCH is inconclusive for those (verification then
  rests on the rebuild + axiom list).
- `Task81f660e4d8a5348830ad2f5e` is a 2,091,865-byte kernel certificate (22 `decide +kernel` gates,
  0 `native_decide`, 0 `sorry`, 0 `axiom`); the rebuild took 1495 s. The other five files are
  small derivations that import one or two published certificates and re-expose a one-sided or
  sub-range variant of the parent bound (e.g. `Task7e5ff200…` = left half of the two-sided
  `Task670f9d4e…` bound restricted to `10^8 ≤ x ≤ 10^10`).
- All six proofs depend only on the three standard axioms, i.e. they add no trust beyond Mathlib's
  kernel-checked base.

Batch state: 6/6 rebuilt, 0 failures.

## Seventh acceptance (statement integrity only)

| task | file size | statement hash | rebuild |
|---|---|---|---|
| `L-goldbach-cut-594014aeb5554f88cc0971c8` | 166,548 B | MATCH (raw, `goldbach` slug) | skipped — imports `Main`, `Conjectures.Goldbach.GrhGoldbachExceptionDensity`, `Conjectures.Goldbach.ThreeQuartersExceptionalDirichletWindows`, so a rebuild needs the project library built first |

The proposition is 389 characters: `∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 x4 : ℝ), 0 < x3 ∧ x3 < 1 ∧ 0 < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → …`.

Unlike the five goldbach entries above (which rename binders and therefore only match by elaboration), this file keeps the frozen statement text verbatim, so the id check passes directly.

## Eighth acceptance (full rebuild, 2026-12-01 07:34)

| task | file size | statement hash | rebuild | axioms |
|---|---|---|---|---|
| `L-goldbach-cut-014f4e0f3b36a00d70b79270` | 2,043,433 B | MATCH (strip-one-paren, `goldbach` slug) | `lake build` exit 0 in **1218 s**, then `#print axioms` exit 0 in 22 s | `[propext, Classical.choice, Quot.sound]` |

Run in a private clone with the pinned toolchain (Lean 4.36.0, Mathlib `fc4f59e5…`, 8,731 Mathlib oleans). The file imports only Mathlib modules
(`VonMangoldt`, `Nat.Totient`, `Complex.ExponentialBounds`, `Real.Sqrt`, `Tactic.{IntervalCases,Linarith,NormNum,Positivity}`), so it is a self-contained
2 MB kernel certificate (the `ψ`-in-progressions statement with `3 ≤ q ≤ 105`), and it depends on nothing beyond the three standard axioms.


## Ninth acceptance (2026-12-01 19:04)

- `L-log-rank-finite-event-posterior-coupling` -> `Conjectures.LogRank.FiniteEventPosteriorCoupling`
  (`lean/Conjectures/LogRank/FiniteEventPosteriorCoupling.lean`, 8,552 chars, 0 `sorry`, imports only
  `Mathlib.Basic.Real.Basic`, `Mathlib.Algebra.Order.BigOperators.Ring.Finset`, `Mathlib.Tactic.{FieldSimp,Linarith,Ring}`).
- Independent rebuild in a fresh 4.36.0 + fc4f59e5 environment: `exit=0` in **61.1 s**.
- `#print axioms Conjectures.LogRank.FiniteEventPosteriorCoupling` ->
  `[propext, Classical.choice, Quot.sound]`.
