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