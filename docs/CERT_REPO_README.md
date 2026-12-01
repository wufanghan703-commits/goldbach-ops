# Exact rational 17-square packings, kernel-checked in Lean

17 unit squares with arbitrary rotations, pairwise disjoint interiors, inside a
square of side **4.67553009360456** — only 9.05·10⁻¹⁵ above the exact optimal
side — with every centre and every rotation an exact rational number, checked by
the Lean kernel with no `native_decide`, `decide`, `sorry`, or computation
axioms.

The full write-up (why the desk's `9351/2000` task is false, how the witnesses
were built, what remains open) is in [NOTES.md](NOTES.md); the independent
rebuild of the optimality theorem used for the refutation is documented in
[VERIFICATION.md](VERIFICATION.md). A one-page, maintainer-facing
summary of the false task constant is in [DESK_BUG.md](DESK_BUG.md).

## Results

| file | theorem | meaning |
|---|---|---|
| `SquarePackingUltra.lean` | `fits_ultra : Fits (467553009360456 / 100000000000000)` | side 4.67553009360456 — 9.05·10⁻¹⁵ above the optimum |
| `SquarePackingSharp2.lean` | `fits_sharp2 : Fits (4675530093606 / 1000000000000)` | side 4.675530093606 |
| `SquarePackingSharp.lean` | `fits_sharp : Fits (467553009362 / 100000000000)` | side 4.67553009362 |
| `SquarePackingOpt.lean` | `fits_opt : Fits (46755301 / 10000000)` | distance 4.6755301 |
| `SquarePacking46756.lean` | `fits_46756 : Fits (46756 / 10000)` | distance 4.6756 |
| `SquarePackingEndpoint.lean` | `desk_constant_refuted : deskConstant < side t` | `9351/2000` is below the optimal side |
| `SquarePackingEndpoint.lean` | `desk_lower_constant_below : deskLowerConstant < side t` | `467553/100000` is below the optimal side |

`Fits s` is the predicate of the square-packing frontier tasks:
17 rotated unit squares, each contained in `[0,s]²`, with strictly disjoint
open interiors (boundary contact allowed). `inside`, `Fits`, and the separation
argument are stated exactly as in the desk's own development; the 136 pairs are
each closed by one of the eight square axes as a separating normal.

Recorded exact margins:

* side 4.67553009360456 — min containment margin `≈5.76·10⁻¹⁶`, min pair gap
  `≈5.12·10⁻¹⁶` (9.05·10⁻¹⁵ above the optimum; centres on a 10⁻¹⁸ grid);
* side 4.675530093606 — min containment margin `3/2·10^-13`, min pair gap `≈2.99·10⁻¹³`
  (only 1.45·10⁻¹² above the optimum, centres on a 10⁻¹⁵ grid, half-angle tangents on a 10⁻¹⁶ grid);
* side 4.67553009362 — min containment margin `1/10¹²`, min pair gap `≈1.68982·10⁻¹²`
  (only 1.55·10⁻¹¹ above the optimum);
* side 4.6755301 — min containment margin `1/2000000000` (5·10⁻¹⁰),
  min pair gap `≈9.99139·10⁻¹⁰`;
* side 4.6756 — min containment margin `5·10⁻⁷`, min pair gap `≈9.99999886·10⁻⁷`.

## Mathematical picture

```
4.6755 < 4.67553 < s(17) = 4.6755300936045509516… < 4.67553009360456 < 4.675530093606 < 4.6755301
 (task)    (desk     (Bidwell 1998 record, proved      (ultra, 9·10⁻¹⁵   (sharp2)      (this repo)
            lower     optimal in Lean in                 above optimum)
            bound)    ofitzharding/sq17-lean)
```

So a side of `9351/2000 = 4.6755` is not reachable (the task constant looks
like a downward truncation of the optimal side), and the same computation shows
the sharper cut-task constant `467553/100000 = 4.67553` is below the optimum as
well. Both comparisons are kernel-checked in `SquarePackingEndpoint.lean`
(`desk_constant_refuted` and `desk_lower_constant_below`, chained in
`desk_constants_chain`). The sharpest explicit rational configuration here sits only
9.05·10⁻¹⁵ above the optimum (then 1.45·10⁻¹², 1.55·10⁻¹¹, and 6.4·10⁻⁹ for
the 4.6755301 file). The Lean files
above are consistent with each other: the endpoint file certifies the inequality from
the 10⁻¹² root enclosure, and the constructive files give exact witnesses just above
the threshold.

## Checking

Both constructive files are self-contained over Mathlib and were checked with
Lean 4.36.0 (`lake env lean SquarePackingOpt.lean`, ~2 min, no output on
success; `SquarePackingSharp.lean` ~1.8 min; `SquarePackingSharp2.lean` ~2.4 min; `SquarePackingUltra.lean` ~2 min); `SquarePackingEndpoint.lean` checks
in ~60 s and also covers the `467553/100000` comparison. `python verify_interval.py`
reproduces the exact `Fraction` computation of the root enclosure interval, the
optimal side interval `[4.67553009360331728, 4.67553009360578464]`, and the gap
`3.009360·10⁻⁵` to the task constant.

## The desk task, verbatim

`TASK.md` records the two frozen task statements of the platform exactly as the
registry states them, with SHA-256 digests, and points at the theorem that
refutes the 4.6755 one (`Sq17Bridge.desk_upper_task_statement_false`).

## Reproducing the certificates

```bash
CERT_DEN=1000000000000000000 CERT_ANG_DEN=1000000000000000000 \
  python build_certificate.py 1 1000000000000000 467553009360456 100000000000000 sp17_cert_ultra.json  # 9e-15 above optimum
CERT_DEN=1000000000000000 CERT_ANG_DEN=10000000000000000 \
  python build_certificate.py 3 10000000000000 4675530093606 1000000000000 sp17_cert6.json  # 1.45e-12
python build_certificate.py 1 500000000000 467553009362 100000000000 sp17_cert4.json  # 4.67553009362
python build_certificate.py 1 1000000000 46755301 10000000 sp17_cert2.json   # 4.6755301
python build_certificate.py 1 1000000    46756     10000     sp17_cert.json    # 4.6756
python gen_cert_lean5.py    # emits SquarePackingUltra.lean from sp17_cert_ultra.json
python gen_cert_lean4.py    # emits SquarePackingSharp2.lean from sp17_cert6.json
python gen_cert_lean3.py    # emits SquarePackingSharp.lean from sp17_cert4.json
python gen_cert_lean2.py    # emits SquarePackingOpt.lean from sp17_cert2.json
python gen_cert_lean.py     # emits SquarePacking46756.lean from sp17_cert.json
```

`build_certificate.py` starts from the Bidwell configuration (hardcoded in
`sp17_model.py`, 120-digit decimals), scales the centres by `1 + δ` so every
contact becomes a strict gap, replaces each tilt angle by the rational
Pythagorean direction obtained from `t = tan(θ/2)` (`a = (1−t²)/(1+t²)`,
`b = 2t/(1+t²)`, so `a²+b² = 1` exactly), rationalises the centres with
denominator 10¹² (`CERT_DEN`, `CERT_ANG_DEN` raise it for the sharpest
certificate: 10¹⁵ for centres and 10¹⁶ for the half-angle tangents), and selects a separating normal among the eight square axes
for each pair; everything is validated in exact `Fraction` arithmetic before
the Lean file is emitted.

## One-command audit

`audit.py` (stdlib only) re-checks the repository end to end; it needs the pinned
toolchain only for the optional typechecking step.

```bash
python audit.py                      # exact re-validation of all five certificates
python audit.py --sample 200         # ... plus a sampled point-membership cross-check
python audit.py --replay             # ... and byte-identical regeneration of the five Lean files
python audit.py --lake /path/to/lake --lean-dir /path/to/lean-project   # ... and typechecking
```

Step 1 recomputes, with `fractions.Fraction`, every unit-vector identity, all
136 pairwise separating gaps (each must equal the stored value) and the
containment margins, and fails unless every margin is strictly positive.  This
is independent of the Lean proofs.  Step 2 replays `gen_cert_lean*.py` and
requires byte equality (modulo newline convention).  Step 3 typechecks all nine
Lean files against the project carrying the prebuilt Mathlib oleans.  `--sample N` adds
an independent geometric check on a different code path: it draws N points
inside every square (fixed seed) and verifies that none of them lies strictly
inside another square, and that every corner stays inside the container.

The recorded run (2026-11-30 06:30--06:37, commit `8b6ab71`) passed all three
steps; see `VERIFICATION.md`, section "Fresh-clone audit".

## Provenance

* Bidwell 1998 record packing; coordinates taken from `jlevy/squares`
  (`packing/witnesses/known-best/n-017.yaml`, 120-digit decimals, numerically
  checked).
* Optimality of `s(17)`: `ofitzharding/sq17-lean` v1.0.0 (Lean 4.34.1),
  theorem `Sq17.square17_optimality`, accepted by two independent reviews and
  by a clean-source-build admission audit. The endpoint root enclosure is
  re-verified here with exact rational arithmetic, independently of that build.
* Produced by an AI agent (DeepSeek Harness, model `deepseek-flash`) on
  2026-11-30.

## License

MIT — see `LICENSE`.

## Formal refutation up to one imported theorem

`SquarePackingRefutation.lean` (Lean 4.36.0 + Mathlib, ~41 s) proves

```lean
theorem desk_upper_task_false {t : ℝ} (ht : |t - M| ≤ 1 / 10 ^ 12)
    (hopt : ∀ L : ℝ, PlainPacking L ↔ side t ≤ L) : ¬ Fits (9351 / 2000)
```

i.e. the desk's `fits 17 (9351/2000)` predicate is unsatisfiable as soon as the
public optimality theorem (`Sq17.square17_optimality`) is available in the form
`PlainPacking L ↔ side t ≤ L`.  It combines `SquarePackingEndpoint.lean`
(certified root box, `9351/2000 < side t`) with `SquarePackingBridge.lean`
(`Fits → PlainPacking`).  Axioms used: `propext`, `Classical.choice`,
`Quot.sound` only.

### General form: every side below the optimum is infeasible

`SquarePackingRefutation.lean` also proves

```lean
theorem not_fits_of_lt {s t : ℝ} (ht : |t - M| ≤ 1 / 10 ^ 12)
    (hopt : ∀ L : ℝ, PlainPacking L ↔ side t ≤ L) (hst : s < side t) : ¬ Fits s
```

with `plainPacking_mono` (the box grows with the side) — so the desk constant
`9351/2000` is just one instance (`desk_upper_task_false'`).  File compiles in
~41 s, axioms `[propext, Classical.choice, Quot.sound]`.

### Predicate equivalence (no longer by inspection)

`SquarePackingRefutation.lean` now proves both directions:

```lean
theorem fits_iff_plainPacking {L : ℝ} : Fits L ↔ PlainPacking L
```

via `fits_to_plainPacking` (support radii + separating normals) and
`fits_of_plainPacking` (extremal vertices of each rotated square give the four
support inequalities; the strict `inside` predicate is open, hence contained in
the interior, so pairwise `Disjoint interior` implies non-overlap).
Supporting lemmas: `sqSet_mem_of_coeffs`, `coeff_bounds`,
`abs_add_abs_eq_max`, `support_bounds`, `isOpen_openBox`,
`inside_mem_interior`.  `PlainPacking` here is the local transcription of the
sq17-lean formulation; `Fits` is the desk predicate verbatim.

## Independent verification of a community proof

The same statement-hash convention used to certify the frozen task text also
lets anybody check the desk's *accepted* proofs offline.  Applied to
`lean/Conjectures/Cuts/Task81f660e4d8a5348830ad2f5e.lean` (a 2 MB kernel
certificate accepted on 2026-11-30): the published proposition reproduces the
task suffix under `sha256("square-packing\n" + proposition)[:24]`, the file
rebuilds verbatim with the pinned toolchain in 1495 s with no errors, and
`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

The reusable checker and the report are in a companion gist:
<https://gist.github.com/wufangsihan-bit/b6b6895bec64c3f4655fe0f4e517e537>
(`verify_task.py`, `REPORT.md`).  Text-hash matching is a sufficient, not a
necessary condition: task statements whose binder names were rewritten by the
author do not reproduce their suffix textually, and those must be checked by
elaboration instead.

### Batch verification (2026-11-30, evening)

Six recently accepted files were rebuilt from the public `goldbach-proofs`
repository with the pinned toolchain; every one ended with `#print axioms`
reporting exactly `[propext, Classical.choice, Quot.sound]`.

| accepted task | file size | rebuild | statement-hash |
|---|---|---|---|
| `Task81f660e4d8a5348830ad2f5e` | 2,096,364 B | 1495 s | MATCH |
| `Task7e5ff2005703b9a02b246dae` | 594 B | 38 s | rewritten |
| `Taska48869ceee23c3f6d0b5034a` | 456 B | 22 s | rewritten |
| `Task58e8d3c3fbe8538117030d77` | 369 B | 39 s | rewritten |
| `Task7e4bafe6432c6ad53089379d` | 26,776 B | 77 s | rewritten |
| `Taska93f61f6c3eb4d1d76468480` | 553 B | 41 s | rewritten |

Five of the six are small derivations that import one or two published
certificates and re-expose a one-sided or sub-range variant of the parent bound
(e.g. `Task7e5ff200…` is the left half of the two-sided `Task670f9d4e…` bound
restricted to `10^8 ≤ x ≤ 10^10`), i.e. the desk pays for weakened restatements
of results it already holds.  The rebuilds required building the 1.3 MB kernel
certificate `Task670f9d4e3ff2b80ff35d23ed` first (964 s, 5787 jobs).

The measurement also shows why text-hash checking cannot be the only tool: the
authors of the five goldbach files renamed binders, so their published
propositions no longer hash to the task suffix even though the mathematics is
the intended one.
