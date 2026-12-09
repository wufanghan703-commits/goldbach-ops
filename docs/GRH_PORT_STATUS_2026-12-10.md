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
## 追加（06:40–07:00）：已绿 8 个文件

已通过 `lake build` 的文件（补丁见 `artifacts/grh-port/patch-fixed8-2026-12-10.diff`）：

1. `Lib/General/NumberTheory/QuadField.lean`（StarRing 实例 + coe_star_eq_conj 的 K 层写法）
2. `Lib/General/NumberTheory/QuadFieldSplitting.lean`（import CoprimeValuation、CharP、absNorm_eq_natCard）
3. `Lib/General/NumberTheory/ClassNumberBound.lean`（absNorm_eq_natCard 桥 + maxHeartbeats）
4. `Lib/ClassField/Places/ProfiniteGalois.lean`（IsLocallyConstant 闭集）
5. `Lib/General/Analysis/OstrowskiTaussky.lean`（maxHeartbeats 0 置于 docstring 前）
6. `Lib/General/LinearAlgebra/CommonEigenvectors.lean`（自补 `exists_max_image_finite`，新版无 Set.exists_max_image）
7. `Lib/General/Measure/SubgroupIntegral.lean`（setIntegral_char 的 ite 分支显式化）
8. `Lib/General/Combinatorics/Average.lean`（`Submodule.one_le` 显式限定）

剩余需修（错误已定位）：CircleMean(2)、HolomorphicIntegral(6)、AdeleTopology(6)、RibetCramer(4)、ReducedClosure(2)、OpenSubfunctors(2)、PolarLandau(3)、ValuationPair(1)、InterlacingCone(17)。多为 proof-level 漂移（grind/tactic/API 结构），非机械替换。
