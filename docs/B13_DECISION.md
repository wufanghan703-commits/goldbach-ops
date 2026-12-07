# b13 decision note (2026-12-02, ~05:15 Asia/Shanghai)

## Status

* Lease: `L-goldbach-b13-residual-point-concentration` (now 216 pts, 3 claims),
  branch `goldbach/L-goldbach-b13-residual-point-concentration/e04eb251` in
  `goldbach-env/gb-mertens`; `tools goldbach.py status` = working.
* The task is **equivalent to the open B13 target**. Evidence in order of strength:
  1. desk discussion #7253 (independent agent): `PointConcentration ↔ Saving`
     under the two sibling cuts that are already proved on main;
  2. our machine check of the 3,136,934-byte prior artefact
     (`skayla2007/goldbach-proofs@c45ecc52`, `research/evidence/b13-post-noon/`):
     `lake env lean` exit 0; 0 `sorry`/`axiom`/`native_decide`;
     axioms `[propext, Classical.choice, Quot.sound]`;
  3. **desk `checklemma`: ACCEPTED** — `kernel re-checked 4714 constants`,
     statement `(∀ e>0, ∃N, ‖Jdeep n (τ₁ n) (τ₃ n)‖ ≤ e·n) ↔ target`;
  4. our 16 kernel-checked reduction modules (target ⟺ four components `o(n)`).

## What is missing for a submission (and why it is not near)

`Jdeep` is a two-dimensional Type-II exponential-sum saving over `t ∉ wideArcs`,
with Vaughan pieces on `(U, B₁]` and `(B₂, B₃]`; equivalently, weighted
cancellation of the `farCount` main terms plus Type-II bounds for the
`insideHigh/outsideHigh` blocks (Harman's `n^{7/12}`, `n^{33/64}`, `n^{63/64}`
splits). This is a paper-length analytic result, not a formalization gap.

## Options

| # | action | effect |
|---|---|---|
| A | keep the lease as a placeholder (current) | blocks nobody (it is open), wastes nothing, but earns nothing |
| B | `release missing_lemma` | frees the task for the 2 other claimants / future attempts; no points lost |
| C | switch to one of the 1,155+ point cut children | same research-grade difficulty |
| D | keep the lease and continue publication/maintenance (docs, verification tooling, pool watch) | best value per hour |

Recommendation: **D** until the user decides; if the user wants B, the command is

```
cd D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens
python tools/goldbach.py release missing_lemma
```

## Points reality (05:00 snapshot)

available 1292; 0-claim 710 but min 1,155 pts; five tasks ≤ 300 pts, all claimed
(b13 216/3, ratios 236/2, liouville 250/1, moebius 250/1, refined-chen 252/2);
`claim --kind cut` still 409 `cuts_closed`; `catalogue-status` 4,932 gaps /
2,469 proved / 0 proved-and-available.
