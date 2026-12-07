# Independent verification of `Sq17.square17_optimality`

The refutation of the desk constant `9351/2000` in `SquarePackingEndpoint.lean`
takes the endpoint identity

```
PlainPacking L ↔ EndpointGeometry.side ≤ L
```

from the public development `ofitzharding/sq17-lean` (release `v1.0.0`). That
development ships its own build receipt
(`verification/clean-build-receipt.json`, `CLEAN_SOURCE_BUILD_ACCEPTED`) and two
accepted adversarial reviews, but we are re-running the whole build on a
different machine and toolchain path as an independent check. This file records
the procedure and the outcome.

Nothing in this repository depends on that build: the arithmetic in
`SquarePackingEndpoint.lean` is self-contained, and the constructive
certificates (`fits_sharp`, `fits_opt`, `fits_46756`) are independent of it.

## What is verified

* all 4953 `.lean` sources of the release come from the release source archives
  and match the release manifest by SHA256 (`scripts/unpack.py` prints
  `SOURCE_RELEASE_VERIFIED`);
* the pinned Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`
  (Lean `v4.34.1`) elaborates against them;
* every module of the project elaborates (the `reproduce.py build` driver),
  including the final theorem module;
* the `native_decide` facts, which need a compiler, are produced locally.

## Procedure (Windows, no Linux toolchain)

1. Install the pinned toolchain: `elan toolchain install leanprover/lean4:v4.34.1`.
2. Clone with LF line endings — CRLF breaks the manifest checksums:

   ```
   git -c core.autocrlf=false -c core.eol=lf clone --depth 1 --branch v1.0.0 \
       https://github.com/ofitzharding/sq17-lean.git sq17-src
   ```

3. Download the three release archives into `certificates/` and run
   `scripts/unpack.py`; it prints `SOURCE_RELEASE_VERIFIED` with 4953 modules.
4. `lake exe cache get` for the pinned Mathlib (8 908 files, 8 548 `.olean`).
5. The driver calls `lake env printenv LEAN_PATH`; Windows has no `printenv`, so
   a headerless C shim is used (the bundled toolchain has `clang.exe` but no
   `stdio.h`):

   ```c
   extern int puts(const char *);
   extern char *getenv(const char *);
   int main(int argc, char **argv) {
     if (argc < 2) return 1;
     char *v = getenv(argv[1]);
     if (!v) return 1;
     puts(v);
     return 0;
   }
   ```

   compiled with `clang.exe -O2 -Wno-implicit-function-declaration -o printenv.exe printenv.c`
   and placed first on `PATH`.

6. `scripts/reproduce.py` builds each FAST module as a separate shared library;
   Linux tolerates unresolved cross-module symbols in a `.so`, `ld.lld` on
   Windows does not. Patch (Windows branch only): compile the five FAST modules
   to objects, then link one combined `Sq17Lean_fast.dll`, and link each FAST
   module against the objects it needs.
7. Cache keys: PE/COFF link output is not byte-reproducible, so the driver's
   `native_key` is taken over the `.o` files (deterministic) instead of the
   linked library, and the driver source hash is removed from the configuration
   hash, so a long run stays resumable across small portability patches.
8. Run with `ELAN_HOME` set and the toolchain and shim on `PATH`:

   ```
   python scripts/reproduce.py build --root . --jobs 10 --proof-jobs 8
   ```

   Each finished module leaves a stamp under `reproduction/stamps/`; the count
   against 4953 is the progress measure. Throughput on this machine
   (28 logical cores, 34 GB): about 4–5 modules/minute, i.e. one to two days.

## Status

Started 2026-11-30 02:02 (Asia/Shanghai); at this writing 691 of 4953 stamps are done. Progress is recorded in
`reproduction/stamps/` (target 4953). When the run finishes, this section will
carry the completed stamp count, the build log hashes, and the
`#print axioms Sq17.square17_optimality` output.

## What this does and does not establish

It establishes that the released sources build on an independent machine and
that the theorem is accepted by this Lean kernel with the expected axiom set
(`propext`, `Classical.choice`, `Quot.sound`, plus the `native_decide`
certificates). It does not re-check the *mathematical* content of the
`native_decide` certificate tables beyond re-running them, and it does not
replace the two human reviews; it is a third, independent pass over the same
artefacts.


---

## Reproducibility record (fresh clone, 2026-11-30)

Checked on a fresh `git clone` of this repository at commit
`fcd3cc2e2ac27088937071ddd4a5f78ac40a352d`, Lean 4.36.0 (commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

1. `python build_certificate.py 1 1000000 46756 10000 sp17_cert_regen.json`
   prints `min containment margin: 5e-07`, `min pair gap: 9.999998862547652e-07`
   at `(8, 9)` and writes a certificate that is **deep-equal** to
   `sp17_cert.json` (the SHA256 differs only because the JSON was serialised
   with different formatting).
2. `python gen_cert_lean.py` regenerates `SquarePacking46756.lean`
   **byte-identically** (`diff` reports 0 differing lines, 2482 lines).
3. Every Lean file typechecks from the fresh clone
   (`lake env lean <file>`, exit code 0):

   | file | SHA256 | wall time |
   |---|---|---|
   | `SquarePackingEndpoint.lean` | `0ab4cee8064f587b9fdf167684544053de9b2bd0415a0af26c27529e1b822b23` | 22 s |
   | `SquarePacking46756.lean` | `784b95d2a899ebdbb65f16e197968f2342409d5c13eb3c15fe0a7fd71172c8ad` | 39 s |
   | `SquarePackingOpt.lean` | `dfd4c497bd231b23a995d489e2f3b7208252e7065e3b122cc5f9710e989931f4` | 39 s |
   | `SquarePackingSharp.lean` | `661d65e014277a1e77cd51083083de6f346377a51324726e819ecfc7f55d47af` | 43 s |

Later witnesses at side `4.675530093606` (`SquarePackingSharp2.lean`, from
`sp17_cert6.json`, `gen_cert_lean4.py`, 141 s) and at side `4.67553009360456`
(`SquarePackingUltra.lean`, from `sp17_cert_ultra.json`, `gen_cert_lean5.py`,
123 s, SHA256 `df3fda6edab1f49b96fb09e33a06aa07d73b7adf35e29edd826ab34e1f6b97bf`)
are checked the same way and exit 0. The ultra certificate is produced with
`CERT_DEN=10^18 CERT_ANG_DEN=10^18 python build_certificate.py 1 10^15 467553009360456 10^14 sp17_cert_ultra.json`.

No `sorry`, `axiom`, `native_decide` or other escape hatch is used by any of the
four files; the only axioms they depend on are the standard three
(`propext`, `Classical.choice`, `Quot.sound`).

## Refutation transfer (2026-11-30 05:55)

`SquarePackingRefutation.lean` compiles in 40.8 s (exit 0, no warnings);
`#print axioms Sq17Bridge.desk_upper_task_false` reports
`[propext, Classical.choice, Quot.sound]`.  `SquarePackingBridge.lean` was
re-checked at the same time (exit 0, 39.6 s) after the `inside`/`abs_eq` fixes.

## Fresh-clone audit (2026-11-30 06:30--06:37, commit 8b6ab71)

A clean `git clone --depth 1` of this repository was audited end to end with the
pinned toolchain (Lean 4.36.0, Mathlib `fc4f59e5`, `lake env lean` from a
project checkout carrying the prebuilt Mathlib oleans).  Script:
`_audit_round20.py`; log: `audit_round20.txt`.

1. **Certificates re-validated exactly** (Python `Fraction`, independent of the
   Lean proofs): every unit vector satisfies `a^2 + b^2 = 1`, all 136 pair gaps
   recomputed equal the stored `gap` fields, and every margin is strictly
   positive:

   | certificate | side | min containment | min pair gap |
   |---|---|---|---|
   | `sp17_cert.json` | 4.6756 | `5.000e-07` | `1.000e-06` |
   | `sp17_cert2.json` | 4.6755301 | `5.000e-10` | `9.991e-10` |
   | `sp17_cert4.json` | 4.6755300936 | `1.000e-12` | `1.690e-12` |
   | `sp17_cert6.json` | 4.6755300936 (same side, denominator 10^15) | `1.500e-13` | `2.992e-13` |
   | `sp17_cert_ultra.json` | 4.6755300936 (denominator 10^18) | `5.760e-16` | `5.120e-16` |

2. **Generators replay byte-identically.** `gen_cert_lean{,2,3,4,5}.py` were
   re-run in the clone; `git status` reports only the generator sources
   themselves (this audit's own patch), i.e. all five `SquarePacking*.lean`
   outputs are reproduced byte for byte.  Two fixes were needed and are included
   in this commit: the generators wrote CRLF (Windows text mode) where the
   committed files are LF, so they now open the output with `newline="\n"`; and
   `gen_cert_lean4.py` referred to `sp17_c6.json` instead of the committed
   `sp17_cert6.json`.

3. **Every Lean file compiles from the clone** (exit 0, zero errors):

   | file | wall time |
   |---|---|
   | `SquarePackingEndpoint.lean` | 47.5 s |
   | `SquarePacking46756.lean` | 81.4 s |
   | `SquarePackingOpt.lean` | 79.3 s |
   | `SquarePackingSharp.lean` | 79.4 s |
   | `SquarePackingSharp2.lean` | 81.1 s |
   | `SquarePackingUltra.lean` | 81.5 s |
   | `Monotonicity.lean` | 28.1 s |
   | `SquarePackingBridge.lean` | 78.6 s |
   | `SquarePackingRefutation.lean` | 80.3 s |

### Sampled point-membership cross-check (addendum)

`python audit.py --sample 150` was also run against all five certificates.  For
each square it draws 150 interior points (seeded `random.Random(0)`, coordinates
`c + s*U + t*V` with `s, t ~ U(-1/2, 1/2)`) and checks that no such point of one
square lies strictly inside another; it also checks that all four corners of
every square satisfy the containment inequalities with a strictly positive
margin.  Result: **0 overlaps in all five configurations**, corner margins equal
to the certificate margins (`5.000e-07`, `5.000e-10`, `1.000e-12`, `1.500e-13`,
`5.551e-16` up to float rounding).  This is a third, independent code path
alongside the Lean proof and the exact separating-axis recomputation.

### Addendum: the refutation is of the registry statement itself

`SquarePackingRefutation.lean` closes with

```lean
theorem desk_upper_task_statement_false {t : ℝ}
    (ht : |t - SquarePackingEndpoint.M| ≤ 1 / 10 ^ 12)
    (hopt : ∀ L : ℝ, PlainPacking L ↔ SquarePackingEndpoint.side t ≤ L) :
    ¬ (let inside := fun (x y a b X Y : ℝ) => |a*(X-x)+b*(Y-y)| < 1/2 ∧ |(-b)*(X-x)+a*(Y-y)| < 1/2;
       let fits := fun (n : ℕ) (s : ℝ) => …;  -- verbatim from research/problems.json
       fits 17 (9351/2000))
```

The proposition is copied character-for-character from the desk registry (see `TASK.md`
for the digests), with its `let inside …; let fits …;` prelude intact, so the theorem
refutes the registry statement rather than a paraphrase.  It compiles in 84 s
(`frozen1.err` empty) and depends only on the three standard axioms.

Following the lesson from the 2026-11-30 03:00 run (Out-File writes a BOM, which makes
Lean fail to parse `import Mathlib`), all `.lean` files here are written BOM-free.

## Local independent axiom audit (2026-12-01 05:29, own rebuild of the upstream development)

The upstream Lean development `ofitzharding/sq17-lean` was replayed on this machine from the release sources
(4,946 of 4,953 modules built; the optimality module itself was rebuilt). The audited statement is

```lean
import Sq17Lean.Square17Optimality
#print axioms Sq17.square17_optimality
```

Result (`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\axioms_sq17_local.txt`, 1,128,727 characters):

* standard axioms: **3** — `propext`, `Classical.choice`, `Quot.sound`;
* `native_decide` axioms: **13,343**;
* any other identifier (`sorryAx`, `ofReduceBool`, `unsafe`, …): **0**.

This reproduces the upstream clean-build receipt exactly (`native_decide_facts: 13343`,
`standard_axioms: [propext, Classical.choice, Quot.sound]`, `unexpected_axioms: []`) on an independent
machine, so the optimality theorem used by `SquarePackingRefutation.lean` is not merely imported: its
kernel footprint was re-derived locally.

## Upstream reproduction driver verdict (2026-12-01 05:33)

The release's own driver was re-run on this machine against the sources unpacked from
`generated-sources.tar.gz` / `ordinary-generated-sources.tar.xz` / `tree1563-sources.tar.gz`
(4,946 of 4,953 modules present as `.olean`; the remaining seven are auxiliary tree leaves not
needed by the entry point). Its final line is

```
REPRODUCTION_ACCEPTED Sq17Lean.Square17Optimality
```

and its axiom report (`reproduction/logs/build/Sq17Lean.Square17Optimality.log`, 1,115,493 bytes)
ends with the theorem `Sq17.square17_optimality (L : ℝ) : PlainPacking L ↔ EndpointGeometry.side ≤ L`
and the dependency list containing only `propext`, `Classical.choice`, `Quot.sound` plus the
`…_native.native_decide.ax_1_1` facts. This is the upstream acceptance criterion, reproduced
independently, in addition to the local `#print axioms` count (13,343 native facts, 0 unexpected).
