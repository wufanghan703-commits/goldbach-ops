# PARI primecert 导出格式笔记（2026-12-06）

结论先行：PARI 2.19.1 **不导出** desk `Row(n,a4,a6,x,y,discInv)` 需要的曲线系数与点坐标；`primecert` 返回的 5 元组只含 (N, t, s, m, [u,v])。

实测 N = 10^60 + 7（N > 2^64，无需短路）：

- `v = primecert(N)` → `t_VEC` 长度 7（7 步）。第 1 步：
  `[N, t=-911929653629789132578318642943, s=1021, m'=235538696342886236069371209536989236216731119403467626326637, [794...102, 290...800]]`
  其中 `m = N + 1 - t` 为 200 bit，`s = 1021` 整除 `m`（`m % 1021 = 0`），`m / m' = 4` ⇒ 第 5 项不是曲线数据。
- `primecertexport(v, 0)` → 文本 "N is prime. Indeed, ispseudoprime(N) = 1 and N < 2^64."（仅伪素数证据）。
- `primecertexport(v, 1)` → PRIMO Format 4：每步 `S=0x..., W=0x..., A=0x..., B=0x..., T=0x...`（A 多为 0），**无 X/Y 点坐标**。
- `primecert(N, 1)` → 另一条 BPSW 链（`[2, 7, 107, ...]`），与 ECPP 无关。

由此：
1. 要生成 desk Row，需从 PRIMO 的 (S, W, A, B, T) 重建曲线与点（或自带 class polynomial / j 计算），PARI 这条 API 不够。
2. 已有 `c316*.txt`、`exp60.txt` 是早期专用脚本导出的完整格式（含 E=[a4,a6] 与 P=[x,y]），`verify_cert.py`/`gen_rows.py` 仍可用。
3. 端到端"任意 n → rows"的下一个实验：用 PRIMO 的 (A,B) 在 Z/S 上找点（Tonelli–Shanks），验证 `m·P = O` 与 `(m/q)·P ≠ O`，再把点写回 Row。
## 更正与突破（同日 20:10）

`primecert(N)`（flag=0，ECPP）返回的每个元素是 **(N, t, s, a, (x, y))**：

- `m = N + 1 - t` 是曲线阶；`s | m`；`(N, a4=a, a6=y² - x³ - a·x, P=(x,y))` 满足
  `m·P = O` 且 `(m/s)·P ≠ O`（对 N=10^60+7 的 7 步全部验证通过）。
- 链：`N_{i+1} = m_i / s_i`（不是 `s_i`）。
- 导出命令：
  `v=primecert(N); lines=vector(#v,i,Str(v[i][1],";",v[i][2],";",v[i][3],";",v[i][4],";",v[i][5][1],";",v[i][5][2])); write("steps.txt",strjoin(lines,"\n"));`
- `gen_rows2.py steps.txt`：生成 desk `Row(n,a4,a6,x,y,discInv)` 并逐行验 `on-curve`、`discInv`、`m·P=O`、`(m/s)P≠O`；`10^60+7` 得 7 行全过。

## 计时（本机，2026-12-06 20:11）

- `N = 10^316 - 55301`（1050 bit）：PARI `primecert` **1.7 s** 得 49 步；`gen_rows2.py` 生成 49 行 + 逐行验 `m·P=O`、`(m/s)P≠O` **5.9 s**；合计约 **7.6 s** 产出 desk 格式 Row 清单（`steps316_rows.json`）。
- `N = 10^60 + 7`：7 步，全部 7/7 通过。
- 注意：链关系是 `N_{i+1} = m_i / s_i`（`m_i = N_i + 1 - t_i`），不是 `s_i`；Row 字段只需 `(n, a4=a, a6=y²-x³-a·x, x, y, discInv)`。
