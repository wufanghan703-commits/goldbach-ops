# 下游 AP ψ cut 的两份备用证明（2026-12-09）

对应 desk 任务（均 `cut_reason: cuts_closed`，未 claim、未提交）：

| 任务 | 分数 | 语句要点 | 文件 |
|---|---|---|---|
| `L-goldbach-cut-1a48fa1ee6c0b5b7e670fcb6` | 5,044 | 奇模 3≤m≤52、约化类上 `|ψ(x;m,a) − x/φ(m)| ≤ 4√x`，x∈[1e10,1e12] | `artifacts/cuts/Task1a48fa1ee6c0b5b7e670fcb6.lean` |
| `L-goldbach-cut-28c28816cc444572ff8b878e` | 5,171 | 3≤m≤105、偶且 4∤m 的模、约化类上 `≤ 4√x + log x`，x∈[1e10,1e12] | `artifacts/cuts/Task28c28816cc444572ff8b878e.lean` |

两份都是 BMOR 2018 Theorem 1.9（`ResearchSupport.Numerics.bmobr_thm1_9_blanket`，
`|ψ(x;q,a) − x/φ(q)| ≤ 1.745√x`，q≤1e5、x≤1e13）的直接推论：

- 父 cut：`1.745√x ≤ 4√x`；
- 兄弟：`1.745√x ≤ 4√x + log x`（x≥1 ⇒ log x ≥ 0）。

## 编译

环境：Lean 4.36.0 + Mathlib `fc4f59e5`，在 desk clone 的 `lean/` 下：

```
lake env lean D:\CR400BF-5033\leanenv\downstream\Down1a48.lean    # exit 0
lake env lean D:\CR400BF-5033\leanenv\downstream\Down28c2.lean    # exit 0
```

（依赖 `ResearchSupport.Numerics.ApPsiBmorSqrt`，其 olean 来自 PR #8253 源码的本地构建。）

## 提交前提

与 `Task6f9c96a742cea02671ada649.lean` 相同：desk 守卫要求
`import ResearchSupport.Numerics.ApPsiBmorSqrt` 的模块在 main 上存在
（PR #8253 合并后），且该 axiom 进 `checklemma` 白名单。届时把文件放到
`lean/Conjectures/Cuts/Task<id>.lean`、claim 后 `submit` 即可。