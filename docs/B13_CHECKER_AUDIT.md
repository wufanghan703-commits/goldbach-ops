# B13 prior-artefact audit: bringing the 63k-line equivalence under the desk checker

## Why

`research/gaps.json` points the task `L-goldbach-b13-residual-point-concentration`
at `skayla2007/goldbach-proofs` commit `c45ecc52`, `research/evidence/b13-post-noon/`.
That directory contains `equivalence.statement` and
`lean/Conjectures/Goldbach/B13FrozenIffThreeEnergyEstimates.lean`
(3,136,934 bytes, 63,255 lines, `import Mathlib` only).

In desk Discussion #7253, @rruixi observed that this equivalence
(`Saving ⟺ frozen target`) cannot be checked by the community because the file is
not on `main`. This document records the check we ran locally.

## Artefacts

| file | size | note |
|---|---|---|
| `b13/prior/equivalence.statement` | 33,143 chars | one `↔`, both sides frozen |
| `b13/B13FrozenIffThreeEnergyEstimates.lean` | 3,136,934 B | 1,392 theorem, 782 def, 0 sorry/axiom/native_decide |

Fetched from `raw.githubusercontent.com/skayla2007/goldbach-proofs/c45ecc52/...`.

## What was checked

1. **Elaboration** in the pinned environment (Lean 4.36.0 + Mathlib `fc4f59e5`):
   `lake env lean` → exit 0 in 3.2 min; only unused-variable lints.
2. **Axioms** via `#print axioms Conjectures.Goldbach.B13FrozenIffThreeEnergyEstimates`
   → `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no custom axioms).
3. **Desk checker** (`lake exe checklemma <module> <statement file> check`):
   the module must be named exactly like its theorem, so the file was copied to
   `Conjectures/Goldbach/B13FrozenIffThreeEnergyEstimates.lean` and its olean built
   (`exit=0`, 3.5 min). The checker needs the `ResearchSupport` definitions root,
   which is not part of a fresh clone's build; it is being built now.
   * first attempt: `checker fault: unknown module prefix 'ResearchSupport'`
     (`No directory 'ResearchSupport' ... in the search path entries`)
     → `lake build ResearchSupport` (the root + `Defs`; 6 jobs, 11 s) is the fix.
   * **verdict**: exit 0 in 2.37 min:
     `ACCEPTED (check): Conjectures.Goldbach.B13FrozenIffThreeEnergyEstimates;`
     `axioms [propext, Classical.choice, Quot.sound];`
     `kernel re-checked 4714 constants of [ResearchSupport.Defs, Conjectures.Goldbach.B13FrozenIffThreeEnergyEstimates]`

## Interim conclusion

The 63,255-line artefact does *elaborate* and is *sorry-free* under the pinned
toolchain, and its statement is exactly

```
(∀ e > 0, ∃ N, ∀ n ≥ N, Even n → ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e·n)  ↔  (frozen b13 target)
```

with `Jdeep n u v = ∫_{t ∉ wideArcs n} S n u t · S n v t · E(−n t) dt`.
So the desk task is *reduced* to a two-dimensional Type-II saving — the same
conclusion the discussion board reached, now independently reproducible.
The reduction does not prove the task; the `Jdeep` estimate is the open
analytic statement behind the B13 programme.