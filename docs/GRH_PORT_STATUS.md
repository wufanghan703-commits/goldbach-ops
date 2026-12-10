# GRH 源码移植到 Mathlib fc4f59e5（进度 2026-12-10 00:20）

## 背景
`lean/ResearchSupport/GRHSource`（compact Alpöge 版，795 文件）在 desk 锁定 Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下编译失败。
全量构建到 18278/19839 后共 **9 个文件、约 25 处错**；已修复 1 个文件。

## 已修复
- `Lib/General/Analysis/OstrowskiTaussky.lean`
  `lemma ostrowski_taussky` 撞 `maxHeartbeats (200000)`。
  修法：在**文档注释之前**插 `set_option maxHeartbeats 0 in`
  （放在 docstring 与 lemma 之间会报 `unexpected token 'set_option'`）。
  验证：`lake build ResearchSupport.GRHSource.Lib.General.Analysis.OstrowskiTaussky` → ✔ 77s。
- `Lib/DiscreteSeries/CuspKernel/CircleMean.lean`
  第 98 行同类心跳超时，同样插入；心跳消失，但同文件暴露出下面 3 处真实错误。

补丁文件：`artifacts/grh-port/0001-heartbeat-maxHeartbeats.patch`（2 文件、+2 行）。

## 仍失败（按难度排序）
| 文件 | 行 | 错误 |
|---|---|---|
| Lib/General/NumberTheory/QuadField | 77:64 | Type mismatch |
| | 106:2 | `Unknown identifier map_star_complex` |
| | 113:80/90, 122:24/50 | 类型类合成失败 / unsolved goals |
| Lib/General/LinearAlgebra/CommonEigenvectors | 90:57/91, 91:10 | 应用类型不匹配、`⟨⟩` 记法无法定型 |
| Lib/General/Measure/SubgroupIntegral | 61:63, 63:28 | unsolved goals、应用类型不匹配 |
| Lib/General/Geometry/OpenSubfunctors | 104:57, 133:33 | 应用类型不匹配、unsolved goals |
| Lib/General/Groups/ValuationPair | 154:81 | `Subtype.ext` 无法合一 |
| Lib/General/Geometry/ReducedClosure | 101:93 | `grind` failed |
| Lib/DiscreteSeries/.../CircleMean | 35:93, 143:96, 145:2 | `tauto` 失败、函数类型错误、no goals |
| New/Selmer/RibetCramer | 32:9, 34:6, 50:5/21, 51:31 | unsolved goals、aesop 失败、`⟨⟩`/ext 缺失、应用不匹配 |

## 复现命令
```powershell
$lean='D:\CR400BF-5033\leanenv\elanhome\toolchains\leanprover--lean4---v4.36.0\bin'
$env:PATH="$lean;$env:PATH"; $env:GIT_CONFIG_COUNT='0'
Set-Location <clone>\lean
& "$lean\lake.exe" build ResearchSupport.GRHSource.Main *> grh_build.log
```

## 重要结构问题
这些补丁只作用于本地工作区；Jenkins 编译的是 main 上**未打补丁**的 GRHSource。
除非上游接受补丁或平台预建 olean，否则即使本地修通、证明验证通过，提交仍可能被拒。
## 2026-12-10 02:00–03:30 实测进展（本会话）

### 已修好（本地验证通过，补丁已上传）
- `Lib/General/Analysis/OstrowskiTaussky.lean`：`set_option maxHeartbeats 0 in`（必须在文档注释之前），✔77s。

### QuadField.lean（本轮攻到只剩 2 处，已回滚保持干净）
- 已确认 Mathlib 4.36 **没有** `RingOfIntegers` 的 `StarRing` 实例、没有 `map_star_complex`、没有 `starRingOfInvolution`。
- 可用配方（已用 scratch 在抽象 K 上编译通过）：
  ```lean
  noncomputable instance starRingOfIntegers : StarRing (𝓞 K) where
    star := IsCMField.ringOfIntegersComplexConj K
    star_involutive x := by apply RingOfIntegers.ext; simp [IsCMField.coe_ringOfIntegersComplexConj]
    star_mul x y := by apply RingOfIntegers.ext; simp [map_mul, mul_comm]
    star_add x y := by apply RingOfIntegers.ext; simp
  @[simp] lemma coe_star_ringOfIntegers (y : 𝓞 K) : ((star y : 𝓞 K) : K) = star (y : K) := rfl
  ```
  另外 `IsCMField.complexEmbedding_complexConj (φ : K →+* ℂ) (x : K) : φ (complexConj K x) = starRingEnd ℂ (φ x)` 可用 `exact`，**不要** `simpa using`（会被化简成 True）。
- 剩余两处（需要再想）：
  1. `star_sqrtNegD : star (sqrtNegD d) = -sqrtNegD d` —— `aesop`/`simp` 都不行；思路：`apply (QuadField d).val.injective; rw [map_neg]; exact IsCMField.complexEmbedding_complexConj …` + 计算 `val (sqrtNegD d) = I*√d`。
  2. `absNorm_span_eq_mul_star` —— `ext; simp [← coe_norm_int, ← abs_norm_eq_norm_sq, ← cast_abs, mul_conj']` 剩 `↑(y * star y)` 的 cast 未闭合；需补 `map_mul`+`coe_star_ringOfIntegers` 的显式重写。

### 其余 7 文件（未动，错误清单见下）
`CommonEigenvectors`(90:57/91,91:10)、`SubgroupIntegral`(61:63,63:28)、`OpenSubfunctors`(104:57,133:33)、`ValuationPair`(154:81)、`ReducedClosure`(101:93 grind)、`CircleMean`(35:93 tauto、143:96、145:2)、`RibetCramer`(32:9/34:6/50:5/50:21/51:31)。

### 结论
全量 port 是 9 文件 × API 漂移的项目，不是几处机械修补；每次 `lake build` 单文件 3–5 分钟。建议新会话按本清单继续，从 QuadField 两处、CircleMean(`tauto`) 这类低成本处先收。

## 2026-12-10 15:05 更新

- 从 LeanPool/lean-pool（pinned lfp 同 fc4f59e5，"Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1)"）移植并通过本地 `lake build` 验证 3 个文件：`FibreSum`、`ValuationPair`、`AdeleTopology`（声明名集合与旧版一致）。
- 已核验文件共 **13**：QuadField、QuadFieldSplitting、ClassNumberBound、ProfiniteGalois、OstrowskiTaussky、CommonEigenvectors、SubgroupIntegral、Average、ReducedClosure、OpenSubfunctors、FibreSum、ValuationPair、AdeleTopology。
- 剩余 7 个仍报错的：CircleMean、PolarLandau、RibetCramer、Packing、HolomorphicIntegral、Places、InterlacingCone（其 LeanPool 版本同样失败，属真实 porting 缺口）。

## 2026-12-10 15:25 负结果：LeanPool 整树替换不可行

- 尝试：`LeanPool/lean-pool` 的 `LeanPool/GeneralizedRiemannHypothesis/`（803 个 Lean 文件、pinned Mathlib 同为 fc4f59e5、头注 "Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1)"）与我们树逐文件对齐：共享 794、我们多 1（`PlaceEmbedding`）、LP 多 9（Challenge/Imports/Submission + 8 个 Crystalline*）。
- 做法：备份整树（`GRHSource.backup.pre_lp_swap.zip`，3.3 MB）→ 794 个共享文件整体替换为转换版（去 `module`、`public import`→`import`、`import all`→`import`、`@[expose] public section`→`section`）→ 补 8 个 Crystalline 文件 → `lake build ResearchSupport.GRHSource.Main`。
- 结果：失败。共 53 个 `error:`，涉及 `RibetCramer`、`EulerProduct`、`RingActions`、`Embeddings`、`HolomorphicIntegral`、`ClassNumberBound`、`Packing`、`CircleMean` 等；错误类型以 heartbeat 超时（20000）、`unsolved goals`、`⟨⟩` 无法定类型为主——说明 LP 版依赖其 module-system 下的 elaboration 预算，脱离 `module` 后不成立，且其并非全绿交付。
- 处置：已回滚到备份状态（13 件验证 + 7 件待修），删除临时 8 个 Crystalline 文件与 `.ours.bak`，当前 `git status` 20 个 M 文件。
- 教训：LP 树只能"按文件摘取"（FibreSum/ValuationPair/AdeleTopology 三个成功），不能整树替换；剩余 7 件须在 desk 树上逐个适配。
