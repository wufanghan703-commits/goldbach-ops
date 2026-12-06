# B13 farCount：严格归约与外部定理核对（2026-12-06）

## 1. 精确对象
令 `X_n`、`LL_n` 为冻结语句的行集，`w_n(g)=u n g`、`m_n(h)=vl n h`，`C_n(g,h)=#\{t: edge<t<n-edge, g|t, h|n-t\}`，
`D_n(g,h) = -d n/(g h)`（d=gcd(g,h)），则
`farCount n = Σ_{g∈X_n} Σ_{h∈LL_n} [g h > narrowProduct n] · (w_n g)(m_n h)(C_n(g,h) + D_n(g,h))`。

交换 t 与 (g,h)（C 的定义展开）：
`Σ_{g,h} w m C_n(g,h) = Σ_{t} A_n(t) B_n(n-t)`，
其中 `A_n(t)=Σ_{g∈X_n, g|t} w_n(g)`，`B_n(s)=Σ_{h∈LL_n, h|s} m_n(h)`。
`D` 部分不依赖 t，是显式的除子和：`-Σ_{g,h} w m d n/(gh)`。

## 2. 乘积截断 = 双曲分解
`[gh > P]` 不能直接吸收；标准做法：
`Σ_{gh>P} = Σ_{all} − Σ_{gh≤P}`，而 `Σ_{gh≤P} f(g)k(h) = Σ_{g≤√P} f(g)K(P/g) + Σ_{h≤√P} k(h)F(P/h) − F(√P)K(√P)`，
把 cutoff 问题化成两族**截断除子卷积** `Σ_t A_n^{(Y)}(t) B_n(n-t)`（`A^{(Y)}(t)=Σ_{g|t, g≤Y}w`）。

## 3. 外部定理核对（关键）
- Estermann：`Σ_{n≤N} d(n)d(n+h)` 的误差 `O(N^{11/12+ε})`。
- **Deshouillers–Iwaniec (1982)**：谱方法把二元加性除子问题误差改进到 `O(N^{2/3+ε})`（Kuznetsov 迹公式）。
- Motohashi：一般权 `A(l,α,β;W)=Σ σ_α(n)σ_β(n+l)W(n/l)` 的谱分解与误差。
- 结论：**平滑权下 `Σ_t A(t)B(n-t) = 主项 + O(n^{2/3+ε})` 是已知定理类型**；`n^{2/3} < n`，故只要主项可算且相消，就得到 `o(n)`。
  （来源：Deshouillers–Iwaniec, *An additive divisor problem*, JLMS 1982；Motohashi 专著；Aryan arXiv:1502.06067；Lau arXiv:2509.07556。）

## 4. 真实缺口（不吹）
1. 我们的权 `w,m` 是 Möbius/Λ 型（非光滑、非正），谱方法需要 `L²` 范数与 Kloosterman 和的显式控制——需要把 DI 的定理升级为"任意系数 + 截断"的版本；
2. 主项必须用 Ramanujan 恒等式 `Σ_{f|A} c_f(x)=A·1_{A|x}`（已 kernel 验证 `B13CollapseStatus.sum_divisors_ramanujan`）证明其相消，而截断 `g≤Y` 会破坏完全性，需逐段核对；
3. 数值上 `n≤2^64` 全在 `C≡0` 退化区（all pairs have `gh ≫ narrowProduct`），测不到相消，只能验证恒等式，不能验证误差。

## 5. 下一步（可执行）
- (i) 把 `A_n(t)` 展开成有限个截断除子函数的线性组合（纯组合，可 Lean 化）；
- (ii) 以"假设 DI-型定理（任意系数、截断、误差 n^{2/3+ε}）"为唯一外部输入，形式化 `farCount = o(n)`；
- (iii) 主项相消用已验证 Ramanujan 恒等式逐段算。
## 6. `A_n(t)` 的截断除子展开（组合层，已核）
由定义 `w_n(g)=u n g` 支撑在 `(U n, B1 n]`、`m_n(h)=vl n h` 支撑在 `(U n, K n]` 且 `h` 为素数：
- `A_n(t) = Σ_{g|t, U n<g≤B1 n} w_n(g)` —— 即"带权截断除子函数"，权 `w_n(g)` 在 `g` 上完全显式（μ/Λ/FPrime 的有限和），不依赖 `t`；
- `B_n(s) = Σ_{h|s, U n<h≤K n, h prime} m_n(h)` —— 素数截断除子函数；
- 双曲分解后出现的 `K_n(Y)=Σ_{h≤Y} m_n(h)`、`F_n(Y)=Σ_{g≤Y} w_n(g)` 都是 `Y` 的显式前缀和（可 `decide`/`norm_num` 级）。
结论：`farCount` 的交换和 `Σ_t A_n(t)B_n(n-t)` 属于"截断加权除子卷积"，正是 DI/Motohashi 谱方法的作用对象；剩余工作只是把 DI 定理升级到"任意系数+截断"。