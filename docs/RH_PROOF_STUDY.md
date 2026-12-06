# RH 的 Lean 证明：结构与可借鉴的方法（2026-12-07 学习笔记）

来源（均为外部材料，只作参考）：
- 原始证明：Levent Alpöge，2026-11-20 发布，17,374,215 行 / 175,187 个模块（15.5M 代码行），Lean v4.33.1 + Mathlib 0df444a3；Lean FRO/Mathlib 联合声明认证，MIT 验证页（Andrew Sutherland）列全部内核检查。
- 短版证明：github.com/lsernau/grh-lean（commit 72fead10，2026-11-25），Lean v4.35.0 + Mathlib 56a00585；"readable" 版 803 文件/47.7 万行，"compact" 版 794 文件/11.3 万行，同样五个主定理。
- Schoenfeld 伴侣库：github.com/AndrewVSutherland/schoenfeld-rh-lean（24 文件/3,335 行），把 RH 黑盒转成显式 ψ 界并证明双向等价。

## 一、证明的架构（从模块名读出的方法轮廓）

短版仓库 `src/` 只有两层：

**`Lib/`（1068 文件，重建型基础设施）**
Adelic(110)、ClassField(97)、Shimura(95)、DiscreteSeries(90)、Cohomology(75)、GaloisRep(63)、PadicHodge(61)、PadicComparison(42)、SiegelWeil(40)、LocalGL(36)、GLn(29)、CM(27)、Analytic(15)、Cyclotomic(10)、General(150)、Weil(126)。

**`New/`（525 文件，真正的新数学）**
Spanning(91)、UpperBound(55)、Congruences(53)、Determinant(33)、Selmer(32)、Exchange(31)、Filling(31)、OneLift(24)、Derivatives(23)、Seesaw(21)、Rows(19)、RealPlace(18)、Reduction(17)、Curve(12)、Appendix(9)、Lift(8)、TwistedHecke(8)、Columns(7)、Data(7)、DiscreteSeries(5)、Endgame(4)、Trace(4)、Core(2)、Heights(2)。

读法：证明不是经典解析路线，而是**代数几何/表示论路线**——先建 adele、类域论、Shimura 簇、p-adic Hodge、Galois 表示、离散序列、上同调等整套语言，再用 New 层的"张成/上界/同余/行列式/Selmer/交换/填充/单提升/导出/Selmer 高度"收口。`New.Variety.tiltTheory`（readable 版 lean4lean 单定义耗时 2h12m）是重量级核心定义之一。

## 二、值得直接借鉴的工程方法

1. **对 Mathlib 自己的定义证**：五个主定理就是 Mathlib 的 `RiemannHypothesis` 与 `DirichletCharacter.LFunction` 陈述，challenge 文件只 import Mathlib；因此可用 comparator/独立工具逐字比对陈述。→ 我们做 desk 题也应让"陈述文件"只依赖 Mathlib，把证明件与陈述分离。
2. **两版并行（readable + compact）**：同一批定理两个体量（47.7 万行 vs 11.3 万行），导出（export）比对逐条一致；compact 版给快速核查，readable 版给人读。→ 对我们：证明件可出"精简版 + 可读版"，用同一 export 校验。
3. **重核查基建**：lean4export 导出 4.5–5.2 GB，nanoda/con-leche/con-ron/Lean kernel/lean4lean 多内核复跑；`#print axioms` 只允许 `[propext, Classical.choice, Quot.sound]`；逐模块 replay。→ desk 的 Jenkins 已类似，但"多内核 + 导出比对"值得学。
4. **声明闭包比对脚本**（compare-closures.py）：跨 Mathlib 版本证明"两个 challenge 的陈述是同一 term（允许绑变量重命名）"。→ 我们跨题复用社区模块时可用同样思路核对定义是否漂移。
5. **小体量放大器模式**：schoenfeld-rh-lean 只用 24 文件，把"RH 黑盒"转成 `|ψ(x)−x| < √x log²x/(8π)`（x ≥ 73.2）并证双向等价（另一方向取自 PrimeNumberTheoremAnd 的 ξ/Hadamard 分解）。→ 这是 desk 上"一个大黑盒 + 小 glue"的模板。
6. **注释策略**：原始 17M 行代码无注释；短版 readable 版才补可读性。→ 我们应保持证明件简洁、把解释放 docs（当前做法正确）。

## 三、对 desk 任务的直接可用性（结论）

- `verified-imports.json` 现有 **7319** 个模块，`GRH` 命中 0、`Riemann` 仅 1（desk 自己的 `DiagonalRiemannConstant`），`Zeta` 10 个（`RhZetaZeroSum`、`ZetaTruncatedExplicitPsi`、`ZetaZeroCountExplicit` 等，均为条件式/显式公式工具）⇒ **RH/GRH 证明尚未进入 desk 受信索引**，即便接入也要看 Lean/Mathlib 版本（4.33/4.35 vs desk 的 4.36.0 + fc4f59e5）。
- 即使接入，**RH 也救不了 0.94 型 ψ 带任务**：Schoenfeld 界给 `|ψ(x)−x| < √x log²x/(8π)`，x=1e12 时系数 ≈ 30.3（`log²x/(8π)`），而任务要 0.94 —— RH 只在 `√x log²x` 量级，常数差 30 倍以上；要 0.94 必须零自由区 + 零点数值验证。
- 可用场景：若 desk 开出 **RH 型**任务（如"RH ⟹ 某显式界"或"RH 等价命题"），可直接用 Schoenfeld 模式（小 glue + 黑盒）快速做出。
- b13/cut 两类历史任务的缺口都在"低于 1/2 的零点信息/双线相消"，与 RH 无关。

## 四、监控流程（已并入待命脚本）

`tools/check_rh_imports.py`：抓 `https://www.goldbach.tech/verified-imports.json`，统计模块总数与 `Riemann/GRH/Zeta/Chebyshev/PrimeNumber` 命中，与本地快照 `rh_imports_snapshot.json` 比对，出现新命中即打印 `NEW` 行并以退出码 2 提示。
待命时与 desk `tasks --limit 20` 一起跑；一旦出现 RH/GRH 模块或 RH 型任务，立刻按"challenge=Mathlib 陈述、证明=黑盒+glue"的模式进攻（import 上限 32）。
