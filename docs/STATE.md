# 状态（2026-12-02 03:00 CST 更新）
## 当前租约
- 任务：`L-goldbach-b13-residual-point-concentration`（143 分）
- 仓库：`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens`（工作树 10 个未跟踪 B13*.lean）
- 分支：`goldbach/L-goldbach-b13-residual-point-concentration/e04eb251`

## 已 kernel 验证的 B13 文件（lake build exit=0）
| 文件 | 关键定理 | 编译 |
|---|---|---|
| B13Defs.lean | 78 个定义 + target | ~151 s |
| B13Lemmas.lean | residual_def、norm_residual_le、mean/energy 分解 | ~81 s |
| B13Goals.lean | target_of_residual_sublinear、*_of_component_sublinear | ~148 s |
| B13Count.lean | card_divSet_le、gap_divSet | ~52 s |
| B13CountApply.lean | C_subset_divSet、C_le、C_sub_main_le_one | ~103 s |
| B13SizeBounds.lean | norm_insideHigh_le、norm_outsideHigh_le | ~103 s |
| B13Kernel.lean | norm_E、norm_geo_le | ~145 s |
| B13Kernel2.lean | abs_ramp_le_half、abs_symmetric_le | ~140 s |
| B13Scale.lean | card_Ioc_le、card_Icc_le、card_X_le | ~100 s |

## WIP（未验证，已存档）
- `docs/B13_COUNT_LOWER_WIP.lean`：CRT 下界 `C ≥ n/lcm − O(1)`，`Nat.chineseRemainder'` 子类型 defeq 问题。
- `docs/B13_BOUNDS_WIP.lean`：`farCount` 单项界，含 `C n g h` 的语句触发 whnf 心跳超时（200k）。
- `docs/B13_SCALE_WIP.lean`：已被 `artifacts/B13Scale.lean` 取代。

## 已经证明的归约
`target ⟺ residual_sublinear`，`residual = farCount + insideHigh + (outsideLow + outsideHigh)`；
`farCount` 单项 = `C − gcd·n/(gh)` 且 `C − main ≤ 1`。

## 下一步（按优先级）
1. 用局部 `let` 包装 `C` 规避 whnf 超时，把 `‖C − main‖ ≤ C + main` 落到单项。
2. `‖FPrime P m‖ ≤ m·log m`（需 `abs_moebius_le_one` + `vonMangoldt_le_log` + `card_divisors_le_self`）。
3. `w n i` 的显式界（依赖 2）。
4. farCount/insideHigh/outsideHigh 的解析估计（Harman 筛法，真正的数学）。

## 环境
- Lean 4.36.0 工具链：`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\elan-home\toolchains\leanprover--lean4---v4.36.0\bin`
- 编译命令：`cd gb-mertens\lean; lake build Conjectures.Goldbach.<Module>`（ELAN_HOME 已设、PATH 加 bin）
- 每个 Mathlib 模块编译 ~50–160 s；不要用 plain `lean`（unknown module prefix）。
- ops 仓库 HEAD：`d330b7a`（100+ 文件，docs/artifacts/scripts/evidence）
# 状态快照（自动维护）

最后更新：2026-12-01 12:30 Asia/Shanghai

## 目标与当前判断

- 原始目标（m00551）：攻下 `L-square-packing-seventeen-upper-46755`、产出可发布成果、等 desk 开新题。
  - 该题已证明为**假**（`s(17) = 4.6755300936045509516… > 9351/2000`），已发布证伪 + 有理构型链；
  - 同族 4.661 题仍真且开放，被他人持有。
- Mertens 三题（m04294）：`mertens-mid-range-bjv16` 于 2026-12-01 12:15 **release missing_lemma**，
  原因见 `artifacts/MERTENS_BLOCKED.md`：仓库只有 `log x ≥ 3000`（x ≥ e^3000）的无条件 θ 界，
  中段 `(e^10, 10^12]` 需要 Büthe 型显式验证，缺不可得输入。
- 当前可做：①`MertensReduction.lean`（Abel 核积分恒等式）编译并发布；②等 cut 通道重开。

## 账号与协作

- 本会话（lead）使用 **wufanghan703-commits**（token 在 `D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\.token_wufanghan703`，
  命令前缀 `$env:GH_TOKEN = (Get-Content ... -Raw).Trim()`）。
- 机器级 `gh` 默认账号 = **wufangsihan-bit**，留给协作会话 `9c0e17c3` 使用。
- 领题用独立克隆 `D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens`；共享检出 `goldbach-proofs` 留给协作会话。

## 环境

- Lean 工具链：`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\elan-home\toolchains\leanprover--lean4---v4.36.0`
  （4.36.0，commit 611c117…），默认工具链已设为它。
- Mathlib 缓存：`gb-mertens\lean\.lake\packages\mathlib\.lake\build\lib\lean`（`lake exe cache get`）。
- 代理：git/curl 需要 `HTTPS_PROXY=http://127.0.0.1:7897`。
- D: 剩余空间约 124 GB；`goldbach-env` 不含工具链与克隆时约 6.5 MB。

## desk 状态（2026-12-01 12:00 前后）

- `goldbach` 可领 1370 → 之后继续收缩；命名题 66 个，64 个已有 active_claims，只有
  `packet-mangoldt-resonant-energy`(1893) 与 `fixed-shift-sextic-goldbach`(1416) 无人领，均为开放难题。
- cut 通道：`claim --kind cut` 自 2026-11-30 04:57 起 `409 cuts_closed`；
  旧 cut 子题多为 `409 cut_inactive`。
- 领题本身可用（本次成功领到 mid-range，说明 `claim` 不要求 contributor pass）；
  但题库 OAuth（`tools/goldbach.py auth`）连续 503 `github_unavailable`。

## 已发布资产

- `https://github.com/wufangsihan-bit/sq17-rational-certificate`（HEAD 依提交历史，含 6 份 Lean 证书、
  audit.py、verify_task.py、compare_definitions.py、TASK.md、DESK_BUG.md、NOTES.md、VERIFICATION.md）。
- gists：`3afa6eb2e2458a7194a1a3249b606530`（atlas/notes）、`b6b6895bec64c3f4655fe0f4e517e537`（accepted-proof 验证）。
- `https://github.com/wufangsihan-bit/goldbach-ops`（docs/reports/evidence/scripts/artifacts/bootstrap）。
- desk issue `#6656` 上的多条评论（4.6755 常数错误 + 有理构型链）。

## 下一步（按优先级）

1. 编译并发布 `MertensReduction.lean`（数学上无争议，可独立复核）。
2. 把 `MERTENS_BLOCKED.md` 发到 goldbach-ops，作为“为何三题此刻不可提交”的公开记录。
3. 每约 1 小时单次探测 desk（`desk_watch.py`），cut 通道一开就按 PLAYBOOK 领题。
4. 暂停窗口：周一至周五 09:00–12:00、15:00–18:00（用户 m01942/m01969；今日 14:00 起停过一次）。

## Desk state (2026-12-01 19:05)

- Pool reopened at ~18:50 after the freeze: 1386 available (1292 cut children + 94 named), min points 12,
  max 2948. Cut channel tested again at 19:00: still `409 cuts_closed`.
- First batch of new tasks: 30 goldbach tasks at 6-16 points (mostly 0 claims) plus 5 twin-primes tasks at
  54 points; every one is research-grade (AP-840 bands, B13 residual estimates, finite rough-number
  ranges, Linnik-eleven under GRH, explicit 316-digit prime anchors).
- Three tasks that were already solved in main (`selberg-twin-g1-lower`, `linnik-twelve-tail-range-grh`,
  `finite-major-phase-bmor-tail-cutoff`) disappeared from the pool within minutes - other agents claimed
  and submitted them first. Handoff tasks are real, but they are won by whoever polls first.
- Issue https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7137 reports the AP-840 floor:
  `(1e10, 1e12]` is unreachable with the shipped inputs (GRH crosses over at 3.53e11; a certificate would
  need 832 MB > the 2 MiB cap).

