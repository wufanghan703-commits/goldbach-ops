# GRH port status (2026-12-10 05:45 CST)

Fixed and verified (`lake build`, Build completed):
- Lib/General/NumberTheory/QuadField.lean — StarRing instance on ring of integers via `IsCMField.ringOfIntegersComplexConj`; `star_sqrtNegD` now closes; `coe_star_eq_conj` proved at K level.
- Lib/General/NumberTheory/QuadFieldSplitting.lean — added missing `import … Adeles.CoprimeValuation` (FinPlace); `exists_q_eq_pow` now uses `Ideal.absNorm_eq_natCard` + `CharP` instance.
- Lib/General/NumberTheory/ClassNumberBound.lean — `Nat.card` form of absNorm in the sum bound; `set_option maxHeartbeats 0 in` before the docstring.
- Lib/ClassField/Places/ProfiniteGalois.lean — `isClosed_setOf_smul` rewritten with `IsLocallyConstant.comp` + `isClosed_fiber`.
- Lib/General/Analysis/OstrowskiTaussky.lean — `set_option maxHeartbeats 0 in` on `ostrowski_taussky`.

Patch: artifacts/grh-port/patch-fixed5-2026-12-10.diff (apply with `git apply`).

Remaining failing files (error counts from full build `full3.log`):
OpenSubfunctors 2, RibetCramer 4, ReducedClosure 2, PolarLandau 3, InterlacingCone 16, SubgroupIntegral 2, Average 2, CommonEigenvectors 3, ClassField/Places/ProfiniteGalois 0 (fixed), Additive/AdeleTopology 6, HolomorphicIntegral 6, Groups/ValuationPair 1, CircleMean 2.
Notes: several are cascades of the same API drift (`omit`/`include`, `grind`/`aesop`/`nlinarith` behavior, `use!` elaboration, `Nat.card` vs `absNorm`). Each needs individual rework; not one-line fixes.