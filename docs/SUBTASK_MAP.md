# 子题（cut 子题）可行性地图 — 2026-12-01

## 结论速览

- 当前可领 cut 子题 **1303** 个（`tasks --limit 2500`，10:50 快照），命名题 66 个。
- 我领了一个子题做试验：`L-goldbach-cut-1bf54398bd03ed7c0822bb8a`（842 分）。
  冻结语句（节选）：`∀ x1 x2 x3 : ℕ, 3 ≤ x1 → x1 ≤ 105 → x1 ≤ 30 → Even x1 → 10 < x1 → x1 ≤ 20 → x1 ≤ 16 → 12 < x1 → x2 < x1 → x2.Coprime x1 → 8000000000 ≤ x3 → |∑_{x15 ∈ range (x3+1), x15 % x1 = x2 % x1} vonMangoldt x15 − ↑x3 / ↑x1.totient| ≤ ↑x3 / (840 * log ↑x3)`。
  即 **q ∈ {14,16}、x ≥ 8·10⁹ 上的双侧 AP ψ 误差界**，常数 840。
- 判定：**不可证**（缺 `x ∈ [8·10⁹, 10¹²)` 的双侧显式界），已 `release missing_lemma`，无反复领取。
- 对全部 1303 个子题做了两轮机械筛查：文本哈希还原（fresh main 6397 个 .lean、全部 binder 类型 ×4 变体）命中 **0**；说明子题语句是任务台改写生成的，离线不可见。

## 已发布模块覆盖的 (q, x) 单元格（常数 840，双侧/单侧）

| 文件 | q 范围 | x 范围 | 侧 |
| --- | --- | --- | --- |
| `Taskc984750b…` | 3 ≤ q ≤ 10 | 8e9 ≤ x ≤ 1e10 | 双侧 |
| `Task51ebe210…` | 偶数 4 < q ≤ 10 | 8e9 ≤ x ≤ 1e10 | 双侧 |
| `Task56fd6579…` | 3 ≤ q ≤ 10 | 8e9 ≤ x ≤ 9e9 | 双侧 |
| `Task0d2e6d8f…` | 3 ≤ q ≤ 10 | x > 1e12 | 双侧 |
| `Taskcf7138e7…` / `Taskfe7fb958…` | q ≤ 10（素数 / 合数） | x > 1e12 | 双侧 |
| `Taskda667fd7…` | q ≤ 30 | x ≥ 1e12 | 下侧 |
| `Taske4ac785c…` / `Task8e37576b…` | q ≤ 30 / q ≤ 15 | x ≥ 1e12 | 上侧 |

**空格**：`q ∈ (10, 30]` 的 `[8e9, 1e12)` 区间、以及 `q ≤ 10` 的 `(1e10, 1e12]` 区间，均无任何已发布模块覆盖（fresh main `9eaa39e3` 全库 grep 证实：没有带 `¬x3 ≤ 10^10` 或中间段的 840 号 Task）。

## 子题族的依赖结构

`fixed-ap-bmor-psi`（命名题，2184 分，5 claims）被拆成
- q 层：`q ≤ 6`、`6 < q ≤ 10`、`q ≤ 20`、`12 < q ≤ 16`、`16 < q ≤ 20`、`20 < q ≤ 30`、奇素数层、奇合数层、`q ≤ 16`、`q ≤ 20` …
- x 段：`8e9–1e12` 上界/下界、`10^10–10^11`、`8e9–9e9`、`q=105` 的 `x/(3360 log x)` 剩余段、Büthe 表段 …

所以任何一个 q 层子题要证，都必须先有中间段显式表；而中间段子题（`8*10^9 <= x3 <= 10^12 上的显式 BMOR von Mangoldt 上界/下界`）**正是当前没人证的开放子题**（955/950 分）。

## 若要突破，需要什么

1. BMOR22（Bennett–Martin–O'Bryant–Rechnitzer 或同源工作）在 `[8e9, 1e12]` 的显式零点表（Büthe 2018 型），形式化为 `Lean` 的区间证书（可 `decide +kernel`，参考 `Task81f660e4…` 的 2 MB 证书风格）；
2. 或一个 `θ(t) − t` 的显式界（`|θ−t| ≤ ε t`）在 `t ≥ 8e9` 上的 Lean 形式化，同样需要零点表。

两者都不是现有已验证模块能拼出来的，也不是本机算力能枚举的（区间 10^12 量级）。

## 备查命令

```powershell
# 领取（新账号）
$env:GH_TOKEN = (Get-Content D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\.token_wufanghan703 -Raw).Trim()
cd D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens
python -X utf8 tools\goldbach.py claim <TASK_ID> --problem goldbach
# 释放
python -X utf8 tools\goldbach.py release missing_lemma
```