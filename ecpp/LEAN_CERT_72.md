# 可提交件：ECPP Lean 证书（10^72 + 39）

状态：**已通过 `lake build` 内核验证**（Lean 4.36.0 + Mathlib fc4f59e5，4167 jobs，29 s）。

- 文件：`ecpp/Ecpp72.lean`
- 内容：6 行 `Rfc11Top316Batch.Row`（PARI/GP `primecert` 生成）+ 终端素数 `40786801054186867` 的 Lucas 证书 + `prime_of_checked_rows`。
- 结论：`theorem ten_pow_72_add_39_prime : Nat.Prime 1000000000000000000000000000000000000000000000000000000000000000000000039`
- 依赖：仅 `Conjectures.Goldbach.Rfc11Top316AnchorBank`（verified-imports 社区模块，Mathlib-only）。

## 关键格式事实（踩坑记录）
1. PARI 每步 `(N, t, s, a4, P)`，`m = N+1−t`，`q = m/s`；链 `N_{i+1} = q_i`。
2. desk 的 `Row` 要求**点 P 的阶为 q**，即必须把 PARI 给出的阶-m 点 **约化**：`Q = s·P`（在 `y²=x³+a4x+a6 (mod N)` 上算），再验证 `q·Q = O`。直接用原始 P 会使 `checkRows = false`。
3. `discInv = (4a4³+27a6²)⁻¹ mod N`（**不是**负判别式的逆；checkRow 检查 `(4a³+27b²)·discInv ≡ 1`）。
4. `decide` 需 `set_option maxRecDepth 100000`，`replayDone` 递归深。
5. 终端素数需嵌套 Lucas 证书（本文件给了 40786801054186867、15121、41131、1561423、1321、457、197 的链）。

## 如何变成 desk 提交
平台提交要求证明文件的定理**逐字匹配某任务的冻结语句**。当前池子里没有"证明这个素数"的任务，所以本件是**通用模板**：拿到任何 prime-certificate 型任务（如 rfc-* 的 `prime_<n>`），把 `rows72` 换成该 n 的行、改定理名即可。若任务要求 `Nat.Prime n`，本文件即插即用。