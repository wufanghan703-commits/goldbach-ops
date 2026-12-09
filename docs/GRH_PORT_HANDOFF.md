# GRH 移植交接（2026-12-10 01:30）

补丁与失败清单见 `artifacts/grh-port/0001-heartbeat-maxHeartbeats.patch`、`docs/GRH_PORT_STATUS.md`。
本文件给接手者逐文件建议。

## 已做
- `Lib/General/Analysis/OstrowskiTaussky.lean`：在**文档注释之前**加 `set_option maxHeartbeats 0 in` → ✔77s。
- `Lib/DiscreteSeries/CuspKernel/CircleMean.lean`：同法消掉 98 行心跳；余 35:93 `tauto`、143:96 函数类型、145:2 no goals。

## 逐文件建议
1. `Lib/General/NumberTheory/QuadField.lean`
   - 106:2 `map_star_complex` 不存在；实测 `by rfl` 失败 ⇒ 用 `starRingEnd ℂ` 的 `map_*` 引理或 `(QuadField d).val` 的 `map_star` 重写；先 `#check` 找替代。
   - 77:64 类型不匹配、113/122 类型类失败可能与之同源。
2. `Lib/General/LinearAlgebra/CommonEigenvectors.lean` 90:57/91、91:10：`⟨⟩` 无法定型 → 显式写构造子或 `refine ⟨?_, ?_⟩`。
3. `Lib/General/Measure/SubgroupIntegral.lean` 61:63、63:28：应用参数形状漂移，用 `#check` 对目标引理补占位参数。
4. `Lib/General/Geometry/OpenSubfunctors.lean` 104:57、133:33：同上，注意 coercion。
5. `Lib/General/Groups/ValuationPair.lean` 154:81：`Subtype.ext` 结论无法合一 → 显式 `funext`/`Subtype.ext` 目标。
6. `Lib/General/Geometry/ReducedClosure.lean` 101:93：`grind` 失败 → 换 `aesop`/手证或补 `grind` 配置。
7. `New/Selmer/RibetCramer.lean` 32/34/50/51：aesop 与 `⟨⟩`/ext 问题，最后攻。

## 复现
```powershell
$lean='D:\CR400BF-5033\leanenv\elanhome\toolchains\leanprover--lean4---v4.36.0\bin'
$env:PATH="$lean;$env:PATH"; $env:GIT_CONFIG_COUNT='0'
Set-Location <clone>\lean
& "$lean\lake.exe" build ResearchSupport.GRHSource.Main *> grh_build.log
```

## 注意
- 改动用 `git diff` 生成补丁；本地工作区最终要还原（`git checkout -- lean/ResearchSupport/GRHSource`）。
- Jenkins 编译 main 未打补丁版；补丁需上游接受或平台预建 olean，否则证明提交仍可能被拒。