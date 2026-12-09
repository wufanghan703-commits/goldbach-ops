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

## 剩余 6 个文件的精确错误（2026-12-10 07:30，供接手）

- **CircleMean.lean**：`143:96` `(this _ ⟨V f, by simp_all [T]⟩)` —— `this` 在 simp 后变成单条不等式，不再是函数；`145:2` `simpa [...] using congr(‖$k x‖).ge` 报 "No goals to be solved"（前一 `refine` 已收尾）。需重排 132–149 的证明骨架。
- **HolomorphicIntegral / AdeleTopology**：依赖 CircleMean，未单独定位。
- **RibetCramer.lean**：`32:9` `erw [show φ _ = ... by ext ⟨⟩; simp [...]; aesop, ...]` 内 `aesop` 留 unsolved（Amitsur 证明）；`50:5/50:21` `⟨⟨_, h₂ g k⟩, by ext x; simpa [ρ] using! ext_iff.1 ...` 的 `ext` 无可用 ext 定理；`51:31` `(basis ..).span_eq` 与 `eq_top_mono` 类型不匹配。
- **ReducedClosure.lean**：`101:93` `use! {...} <;> simp [...] <;> grind` 的 `grind` 在 submodule 闭包（zero/add/smul 封闭性）失败；可改显式 `constructor` 三段 + `simp`。
- **OpenSubfunctors.lean**：`104:57` `IsOpenSub.fieldLocus_le` 里 `fieldLocus V` 参数类型（`Subfunctor X` vs 期望）；`133:33` `use s.toFinite.toFinset.inf J, by simp_all [...]` 留 unsolved（`Set.toFinset`/`Finset.inf` API 变化）。
- **PolarLandau.lean**：`48:94` `iteratedDeriv_complexMGF (interior_maximal ...)` 的 `h` 类型 `(-s).re < 0` 不匹配；`108:46/110:87` `interior_maximal` 的谓词/`Ioi` 参数漂移。
- **ValuationPair.lean**：`154:81` `use! ... <;> first | rfl | (ext i j; apply Subtype.ext; simp [mul_apply])` 在新版结构字面量下 `map_mul'` 不再是 rfl，`ext` 分支也被用于 `map_mul'` 目标而失败；需要把 `map_mul'` 与 `map_one'` 分开证。
- **InterlacingCone.lean**：`55:57/55:38` nlinarith 元变量；`64:65/81:35` 缺 `permStep_apply`；`65:4/77:77/138:8` 多处 `grind` 失败；`99:2` unsolved；`106:2` type class instance expected；`130:72/137:77` aesop/grind。
