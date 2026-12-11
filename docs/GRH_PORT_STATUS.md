# GRH 源码移植到 Mathlib fc4f59e5（终态 2026-12-11 13:55）

## 结论

`lean/ResearchSupport/GRHSource`（compact Alpöge 版，795 文件）在 desk 锁定
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下**已全树编译通过**：

```
lake build   # 默认全部 target
EXIT=0        # 2026-12-11 13:54，日志 D:\CR400BF-5033\leanenv\full_green_check.log
```

工作区 20 文件改动（+1112 / −239），7 个本轮目标文件全部以
`lake build ResearchSupport.GRHSource.<…>.<Module>` 单独复验 exit 0。
7 个文件均无 `sorry`/`axiom`/`native_decide`/`admit`（grep 复核）。

## 本轮 7 件（全部 lake build exit 0）

| 文件 | 修法要点 |
|---|---|
| `Lib/DiscreteSeries/CuspKernel/CircleMean.lean` | 全局 `maxSynthPendingDepth 3` + `maxHeartbeats 4000000`；按上游 full-port（90f0b910a）重写 `integral_idem_mul_eq_zero` 尾部（multiply/invariant/S、`hcn : c^n = -1`、逐点估计、`‖S^n‖ ≤ ‖S^n‖/2` ⇒ `S^n = 0`）；补回 `integral_eq_of_circle_mean`/`integral_to_circle`/`le_of_halving` |
| `Lib/General/Analysis/HolomorphicIntegral.lean` | 新增 `integral_cauchyKernel_circleMap`（吸收 2πI 因子）；`isAnalyticFamily_of_differentiable` 改上游 zero/succ 归纳；`hasFDerivAt_mvPolynomial_eval` 改三分支显式证明 |
| `Lib/Adelic/QuotientMeasure/Packing.lean` | 删两处失败的 `@[to_additive]`（`IsCutoff.measurePreserving`/`measurePreserving_orbitMeasure`/`lintegral_orbitMeasure_lintegral`）；`IsCutoff` 在 compact 版是 `def IsCutoff β := Measurable β ∧ ∀ x, …`（即 `And`），`hβ.measurePreserving` 点记法失效 → 显式 `IsCutoff.measurePreserving hβ`（4 处） |
| `New/TwistedHecke/InterlacingCone.lean` | `z` 引理按上游语义重写：kernel 非零向量 → `permStep_apply` 得 `P * ν (i,j+1) = ν (σ j i, j)` → `(j-1)+1 = j` → `P‖ν‖ ≤ ‖ν‖` 与 `1 < P` 矛盾 |
| `Lib/Analytic/Landau/PolarLandau.lean` | `interior_maximal` 现为 2 参、须显式 `(t := Iio 0) (s := integrableExpSet …)`；`I` 块改 `meromorphicOrderAt_eq_top_iff` 正反向显式构造（假设放宽为 `a < ρ.re`）；加 `maxHeartbeats 1000000` + `maxSynthPendingDepth 3` |
| `Lib/ClassField/Places/Places.lean` | 删多余 `namespace GRH` 外壳（依赖模块在 root namespace，dot-notation 错全消）；`GRH.Ω` → `_root_.Ω`；`h.isEquiv` → `IsPlaceOver.isEquiv`；`exists_above` 处 `let U : OpenSubgroup Γ := …` + `haveI : Fact (IsOpen ↑↑U)` + `haveI : NumberField ↥(fixedFieldOf ↑{…})` |
| `New/Selmer/RibetCramer.lean` | **一行**：docstring 前 `set_option maxSynthPendingDepth 3 in` 作用于 `exists_ribet_element_cramer`（本仓库 `ResearchSupport` lib 未继承上游 `lakefile.toml` 的 `maxSynthPendingDepth = 3`；默认 1 导致 `Ring (↥S)[G]` 合一失败后展开 DivisionRing/CStarAlgebra 等烧光心跳） |

## 关键教训（写给下次）

1. **`lake env lean` 不可信**：`.lake/build` 里混有旧版 full-port olean，`lake env lean`
   会加载它们，制造 `unknown constant GRH.subgroupMonoid`、`Unknown identifier Z1`、
   `tauto` 失效、whnf 爆炸等假错误。**必须用 `lake build <Module>`**（会按当前源码重建依赖）。
2. `ResearchSupport` lib 没继承上游 `maxSynthPendingDepth = 3`：实例合一失败会让 Lean
   展开 `DivisionRing`/`NormedRing`/`CStarAlgebra` 等烧光心跳；docstring 前加
   `set_option maxSynthPendingDepth 3 in` 可根治（RibetCramer 从超时变 exit 0）。
3. `set_option maxHeartbeats … in` 必须放在**文档注释之前**（放 docstring 与 lemma 之间报
   `unexpected token 'set_option'`）。
4. compact 版里若某文件多包了一层 `namespace GRH`，dot-notation 会把接收者推成函数类型，
   报 `Invalid field …` / `environment does not contain Function.…`；先查这层外壳。
5. `@[to_additive]` 对名字无 mul/add 标记的声明会生成同名而报错；对含显式实例参数的
   证明项做翻译也会失败（`Group H` vs `AddGroup H`）——若无人使用增性版本，直接删属性。
6. 旧文档里"11 个文件已绿"是 `lake env lean` 口径，曾含假阳性；本终态以 `lake build` 为准。

## 备份与日志

- 备份目录：`D:\CR400BF-5033\leanenv\`（`*_backup*.lean`、`*_before_*.lean`、`hi_backup\`）
- 验证日志：`D:\CR400BF-5033\leanenv\verify_<Module>.log`、`verify_all.log`、
  `full_green_check.log`
- 子代理工作日志：`cm_*.log`、`hi_*.log`、`ic_build*.log`、`pl_*.log`、`ribet_*.log`
