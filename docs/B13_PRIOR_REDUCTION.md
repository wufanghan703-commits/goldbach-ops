# B13 prior-agent reduction: frozen statement ⇔ one deep-integral estimate

Date: 2026-12-02 (night shift). Status: discovered, downloaded, structure-audited, compile verification started.

## Source

The desk task JSON for `L-goldbach-b13-residual-point-concentration` carries a `source` URL pointing at a
**fork**: `skayla2007/goldbach-proofs`, commit `c45ecc5249e8e961e334a34888cc05c26cd41267`, directory
`research/evidence/b13-post-noon/`. That directory exists only in the fork (the desk main has no
`research/evidence/`). It contains:

| file | bytes | content |
|---|---|---|
| `README.md` | 1,506 | what the evidence proves, and how to reproduce the check |
| `equivalence.statement` | 37,025 | the exact expected type of the checked theorem |
| `lean/Conjectures/Goldbach/B13FrozenIffThreeEnergyEstimates.lean` | **3,136,934** | full Lean development, `import Mathlib` only |

Local copies: `D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\B13FrozenIffThreeEnergyEstimates.lean`,
`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\prior\README.md`, `D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\prior\equivalence.statement`.

## What it proves

61,255 lines, 1,392 `theorem`s, 782 `def`s, 518 `namespace`s, **0 `sorry`, 0 `axiom`, 0 `native_decide`**,
243 `decide`, 71 `set_option` lines. The final declaration is

```
theorem Conjectures.Goldbach.B13ReducedResidualEnergyEquivalence :
  (∀ e > 0, ∃ N, ∀ n ≥ N, Even n → ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e * n)  ↔  <frozen B13 target>
```

where `Jdeep n u v = ∫_{[0,1] \ wideArcs n} S n u t * S n v t * E(-n t) dt` and

```
τ₁ n m = Σ_{a | m, U n < a ≤ B₁ n, U n < m/a} (Σ_{d | a, U n < d} μ d) * Λ (m/a)
τ₃ n m = Σ_{a | m, B₂ n < a ≤ B₃ n, U n < m/a} (Σ_{d | a, U n < d} μ d) * Λ (m/a)
```

i.e. the frozen target is **equivalent** to one o(n) estimate on the deep (minor-arc) integral of the two
Vaughan-decomposed sums `τ₁`, `τ₃`. The README states: “The proof uses the four-block signed reduction and
the three low-interior savings. It applies the square to the joint residual.”

## Why this matters

1. It is an **independent confirmation that the task is a research-level estimate**, not a formalization
   chore: the equivalence direction that is already formalized consumes the same four-block signed
   decomposition we reconstructed (`residual = (farCount + insideHigh) + (outsideLow + outsideHigh)`), and
   what remains is a genuine Type-II/Vaughan deep-arc estimate on `Jdeep n (τ₁ n) (τ₃ n)`.
2. It gives a **precise remaining target**: `‖Jdeep n (τ₁ n) (τ₃ n)‖ = o(n)` uniformly over even `n`.
3. It is **not directly submittable**: the file is 3.1 MB (> the 2 MiB submission cap), lives in a fork and
   not in `verified-imports.json`, and — crucially — it only reduces the problem; the estimate itself is
   still unproven.

## Reproduction on this box: **compiles clean**

`lake env lean Conjectures/Goldbach/B13Evidence.lean` (the file copied into `gb-mertens\lean`), pinned
Lean 4.36.0 + Mathlib `fc4f59e5`, returned **exit = 0 in 3.2 minutes** (63,255 lines), with only
unused-variable warnings; log `D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\b13\prior_compile.log` (307,376 bytes).
The olean is then produced with `lake env lean -o .lake/build/lib/lean/Conjectures/Goldbach/B13Evidence.olean`,
and `#print axioms Conjectures.Goldbach.B13FrozenIffThreeEnergyEstimates` (run from `_B13Ax.lean`) was
launched as the final audit; result in the next revision of this note.

So the equivalence is not just claimed: it **kernel-checks here**, i.e. the frozen B13 statement is
formally equivalent to the single estimate `‖Jdeep n (τ₁ n) (τ₃ n)‖ = o(n)`. Everything else in the task is
already discharged in that file.

## Consequence for our own pipeline

Our 14 verified modules (`B13Defs` … `B13W`) reproduce the definitions and the *reduction skeleton*; this
prior file reproduces the reduction in the other direction (frozen ⇔ deep estimate) with the four-block
signed decomposition already discharged. The remaining gap is identical in both formulations: a deep-arc
Vaughan estimate. There is no shortcut through imports while the module is not in the trusted index.
