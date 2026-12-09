# Alpöge-route 任务线（2026-12-09 夜）

## 池子发现
`tasks --limit 400 --ready-only` 显示 299 条就绪任务，其中新增一族 `alpoge-route-*` 与 `dyadic2k-lit-high-modulus-*`：
点数为 1–29、`active_claims=0`、`takes_cuts=false`，brief 明确允许使用已发布的 Dirichlet GRH。

## 依赖
- `lean/ResearchSupport/GRHSource/Main.lean` 在 main 上（795 文件 / 7.6 MB 源码），导出
  `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`、
  `LFunction_eq_zero_re : DirichletLZerosOnLine` 等五个主结论。
- 本地 `.lake` 中 `ResearchSupport/GRHSource/**/*.olean` 数量为 0 ⇒ 需要先
  `lake build ResearchSupport.GRHSource.Main`（日志 `leanenv/grh_build.log`，预计 1–3 小时）。
- Jenkins 侧同样需要该模块的编译预算（30 分钟上限）——若线上无预建缓存，即使证出也可能因编译超时被拒。

## 首选目标（2 分，270 字符）
`L-goldbach-alpoge-route-post-grh-anchored-log-derivative`
文件 `lean/Conjectures/Goldbach/AlpogeRoutePostGrhAnchoredLogDerivative.lean`，`imports: []`。

```lean
∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
  ∀ s : ℂ, 1/2 < s.re → s.re ≤ 2 →
    let x := s.re-1/2
    χ.LFunction s ≠ 0 ∧
    ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
      2 + 5*(3/2-x) + (3/(2*x)-1)*(4 + Real.log ((q:ℝ)*(2+|s.im|))/2)
```

## brief 给出的证明骨架
1. 非零性：`LFunction_ne_zero_of_half_lt_re`（GRH）。
2. 同高度锚点 `S = 2 + i·Im s`，把 `L'/L(s) − L'/L(S)` 用实部 Poisson 零点和控制。
3. 锚点 Euler 级数界取 2；Gamma 校正用 `Re ≥ 1/4` 上 `|ψ′| ≤ 20`；digamma 级数与 `π > 2` 把锚点实部控到 `4 + log(q(2+|Im s|))/2`。
4. 结论 `(3/(2x)−1)·anchor + 5(3/2−x) + 2`。

## 状态
- 未 claim、未释放任何租约（`L-goldbach-cut-6f9c96a7…` 保持 working，等 session-9c0e17c3 提交）。
- 构建任务在后台运行；构建完成后在本目录补 `*Statement.lean`（可编译的命题定义）与证明文件，再一次性上传。