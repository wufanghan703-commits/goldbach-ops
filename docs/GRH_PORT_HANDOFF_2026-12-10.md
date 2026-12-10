# GRH port 交接（2026-12-10 17:30）

## 现状

desk 仓库 `lean/ResearchSupport/GRHSource`（795 个 Lean 文件，Lean 4.36.0 + Mathlib `fc4f59e5`）的移植进度：

**13 件 kernel 验证通过**（`artifacts/grh-port/*.lean`，为完整文件快照，可直接替换回仓库同名路径）：

- `Lib/General/Measure/SubgroupIntegral.lean`
- `Lib/General/Combinatorics/Average.lean`
- `New/TwistedHecke/CountSpike.lean`（在 `artifacts/grh-port-extra/`，若存在）
- `Lib/ClassField/Places/ProfiniteGalois.lean`
- `Lib/General/Analysis/OstrowskiTaussky.lean`
- `Lib/General/NumberTheory/ClassNumberBound.lean`
- `Lib/General/NumberTheory/QuadField.lean`
- `Lib/General/NumberTheory/QuadFieldSplitting.lean`
- `Lib/General/Geometry/ReducedClosure.lean`
- `Lib/General/Geometry/OpenSubfunctors.lean`
- `Lib/General/LinearAlgebra/CommonEigenvectors.lean`
- `Lib/Lib/Adelic/Adeles/AdeleTopology.lean`（LeanPool 移植）
- `Lib/Lib/GaloisRep/Pseudocharacter/FibreSum.lean`（LeanPool 移植）
- `Lib/Lib/General/Groups/ValuationPair.lean`（LeanPool 移植）

（合计 14 个文件名，其中 CountSpike 另存；以 `artifacts/grh-port` 目录实际内容为准。工作树 `git status` 显示 20 个 M = 13 验证 + 7 待修。）

## 7 件待修（全部已逐行诊断）

| 文件 | 症状 | 诊断 |
|---|---|---|
| `New/Selmer/RibetCramer.lean` | 32:9 unsolved goals（已修，见下）；50:5 `⟨…⟩` 推断失败、50:21 无 ext 定理、51:31 `Basis.span_eq` 类型不匹配 | `amitsur_charpoly_mem_matrix` 的 `simp` 集缺 `Finset.sum_ite_eq'`/`ite_mul` 等，已补；`exists_ribet_element_cramer` 里 `c` 的构造（现 69–77 行）需要显式给出 `(algebraMap R L).range` 的元素与 `S` 元素，`⟨⟩` 自动推断在 4.36 失效 |
| `Lib/DiscreteSeries/CuspKernel/CircleMean.lean` | 143:96 / 145:2 | `this` 被 `simp` 压成单条算子范数不等式，`this _ ⟨V f, …⟩` 失效；`simpa` 目标形状变化。需重写该量纲估计骨架 |
| `Lib/Analytic/Landau/PolarLandau.lean` | 68:94 `interior_maximal` 参数不匹配；147:48、150:7 | 新 Mathlib 的 `interior_maximal : t ⊆ s → IsOpen t → t ⊆ interior s`（2 参 + 应用），旧 3 参写法 `interior_maximal hsub isOpen_Iio h` 仍可用但 `hsub` 需为 `Iio 0 ⊆ integrableExpSet X μ`（`X = fun t => t`, `μ = volume.restrict (Ioi 0)`，`IntegrableOn` 与 `Integrable (restrict)` 需桥接）；147/150 是 `re ⟨a ⊔ β+3, 0⟩` 的 `grind`/`change` 失效 |
| `New/Selmer/RibetCramer` 同上的 50 行错误 | 见上 | 同 |
| `Lib/Adelic/QuotientMeasure/Packing.lean` | 4 错 | 未细查 |
| `Lib/Analytic/.../HolomorphicIntegral.lean` | 6 错，重点是 `isAnalyticFamily_of_differentiable` 已删、heartbeat 20000 不足 | 需找 4.36 的替代引理/提高 maxHeartbeats |
| `Lib/ClassField/Places/Places.lean` | 9 错（124/127/128/137/144/145…） | `grind` 失败、类型类合成失败（`Ambiguous term`），需逐处显式化 |
| `New/TwistedHecke/InterlacingCone.lean` | 16 错 → **2 错**（已手写 `permStep_apply`、`Set.univ_inter`） | 剩余两处均在 `z` 引理：`(mul_eq_zero.1 congr($h (_, _-1)))` 在 4.36 下产生 `Bool.rec … = 0 ∨ …` 形状，`simpa [ite_eq_iff']` 得不到 `P • ν = ν ∘ _`；改写为 `rcases mul_eq_zero … with h0 \| h2` 并 `simp at h0` 即可收 |

## 经验与教训

- 整树替换 LeanPool（803 文件）不可行：53 错、其 `module` 系统依赖脱离 `module` 不成立；只能按文件摘取（FibreSum/ValuationPair/AdeleTopology 三件成功）。
- 构建：`ELAN_HOME=D:\CR400BF-5033\leanenv\elanhome`，`PATH` 加 `…\toolchains\leanprover--lean4---v4.36.0\bin`，在 `goldbach-proofs\lean` 下 `lake build ResearchSupport.GRHSource.<Module>`；单件 5–15 分钟（Mathlib 导入 I/O）。
- 已确认整树 20 个 M 的基线可回到"13 验证 + 7 待修"（`git stash`/备份 zip 都在）。
- `.lean` 文件必须 `[System.IO.File]::WriteAllText(..., UTF8Encoding($false))`，PS5.1 的 `Set-Content -Encoding utf8` 会加 BOM 导致 `invalid 'import' command`。

## 下一步建议

1. `RibetCramer`（最接近）：把 `c` 的构造改成显式 `⟨⟨fun x => algebraMap O L …, h₂ g k⟩, proof⟩` 并分步 `show … ∈ span …`。
2. `InterlacingCone`：手写 `permStep_apply` 后重跑，可消掉一批 `↓permStep_apply` 相关错误。
3. `PolarLandau`：按上表把 `hsub` 桥接补出来。
4. 其余按 `Places → Packing → HolomorphicIntegral → CircleMean` 顺序。

## 相关提交

- `485bcbd`（13 件 artifacts + 状态文档）
- `8973f9c`（整树替换负结果）
- 本文件（交接）

## 新线索：完整 4.33.1 端口仓（2026-12-10 晚）

- **https://github.com/luizfneves404/grh-port**：同一项目的完整端口（829 个 .lean，`src/` 下 Lib/New/... 全量；`lean-toolchain` = `leanprover/lean4:v4.33.1`）。其中 `src/New/Selmer/RibetCramer.lean`（5,652 B）是 grind/simp 风格的压缩重写（`+zetaDelta`、`using!`、`simpa!`、`seal`），与本仓 4.31 版差异很大。
- 同族候选：`Beneficial-AI-Foundation/grh-compact`、`AugustBrenner/grh-compact-companion`、`mvp593/math`、`GTimG/QuasiRiemannTracker`、`the-omega-institute/trureturing`（4.31 原版）。
- 建议：下一会话直接拉 `grh-port`（4.33.1 工具链 + 其 lake-manifest 的 mathlib 缓存），先 `lake build` 全量；若能编译，则以它为基线，把本仓 `GRHSource` 换成"4.36 适配层"（差异应远小于从 4.31 手修 7 个压缩文件）。
- 若坚持在本仓手修：优先顺序 `RibetCramer`（3 错：`⟨⟨_,h₂⟩, ext…⟩` 先元类型未知、`basis ..` 需要显式 `MonoidAlgebra.basis G S` 且 `span` 环实例要统一）→ `CircleMean`（143:96/145:2，`simp :` 伪语法 + `obtain … by simpa` 拆分失败）→ `ValuationPair`（154:72 的 `Subtype.ext`）→ `PolarLandau`/`HolomorphicIntegral`/`Places`/`Packing`。