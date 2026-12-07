# PLAN：攻 L-goldbach-finite-rough-four-fourteen（长期，不停）

任务（冻结，勿改）：模块 `Conjectures.Goldbach.FiniteRoughFourFourteen`，语句
`∀ n : ℕ, 4 ≤ n → Even n → (n:ℝ) < exp(exp 5) → ∃ p, p.Prime ∧ 2 ≤ n - p ∧ (n-p).primeFactorsList.length ≤ 14 ∧ ((n:ℝ) < exp(exp(19/5)) → (n-p).primeFactorsList.length ≤ 4)`。
租约在 `gb-mertens\.git\goldbach-lease.json`（分支 `goldbach/L-goldbach-finite-rough-four-fourteen/2566be18`），**保留，不释放**。

## 一、已完成的归约（D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens\lean\Conjectures\Goldbach\RoughOmega.lean，exit 0）
`Task.finiteRoughFourFourteen_of_pointwise`：只要证明
`hpoint : ∀ n even, n < exp(exp 5) → ∃ 素数 p ≤ n-2，使 n-p 与所有 q ≤ 42043 的素数互素`
就能得到整个任务（因为 42043^15 > e^{e^5} ⇒ 至多 14 个素因子）。小范围再用 7681^5 > e^{e^{19/5}} 得 ≤4。

## 二、更强/更省事的等价路线（加权筛，desk 自己的 FR-9016..9023 程序）
已发布可复用件（main 分支，`lean\Conjectures\Goldbach\`）：
- `FiniteWeightedSieveSupportedRegion`（5,378 B）：`weighted_sum` 恒等式
  `∑_{p∈A0} W z y (n-p) = 2|A0| - Σ_{q∈P} #{p∈A0 : q|n-p} - Σ_{q∈P} #{p∈A0 : q²|n-p}`，且 q|n 时该项为 0。
- `FiniteWeightedSieveFactorCap`（9,246 B）：`WCap.weighted_cap_core`：
  若 `0 < W z y s`、`n ≤ y^{r+1}`、`n ≤ z·y^r`、`z<y`、`2≤s<n`、且 s 的素因子都 ≥ z，则 `s.primeFactorsList.length ≤ r`。
  它是把“权为正”转成“因子数 ≤ r”的官方工具（FR-9017 支持判据的一半）。
- `FiniteSiftedSquareCostHandoff`（95,787 B）：`SiftedSquare.fiber_le`：
  `(B.filter (fun p => q² ∣ n-p)).card ≤ (5760/30030)·n/q² + 5760`（q>13，B 是 z-粗糙集）。
  即平方项的开销已有显式上界。
- `L-goldbach-farey-initial-sieve-lower`（130 KB，已验收）：Goldbach 型下界筛
  `∃ U₀≥8, ∀ U≥U₀, ∃ N₀≥64, ∀ n≥N₀ even : V(n, n^{1/U}) - V(n,√n)/8 ≤ S(n, n^{1/U})`，
  其中 `V(n,z) = |I(n)|·φ(n)/n·∏_{q<z, q∤n}(1-2/q)`，`S(n,z)=#{u∈I(n): gcd(u,n)=1, z < (u(n-u)).minFac}`。
  **但 U₀、N₀ 是存在量化，没有显式值 → 不能直接用于 n ≤ 2.85e64 的全区间**。这是主要障碍。

## 三、参数设计（已算好，需 Lean 验证数值不等式）
- r=4：y=7687，z=7681（(z,y) 内无素数 ⇒ 权恒为 2>0），B₂=exp(exp(19/5))≈2.5911e19；
  条件：B₂ < y^5 = 7687^5 ≈ 2.685e19 ✓；B₂ < z·y^4 ≈ 7681·3.49e15 = 2.68e19 ✓。
- r=14：y=42047，z=42043（(z,y) 内无素数 ⇒ 权恒为 2>0），B₁=exp(exp 5)≈2.851e64；
  条件：B₁ < y^15 ≈ 2.28e69 ✓；B₁ < z·y^14 ≈ 2.27e69 ✓。
- 空区间时 W=2>0 自动成立，故 FactorCap 的 `hW` 免费；**全部剩余内容 = A0 非空**：
  `∃ 素数 p ≤ n-2，n-p 没有 < z 的素因子`（z=7681 / 42043）。
- 若改用非空区间（例如 z=1000，y=7681），A0 的下界筛更容易但线性开销 Σ_{q∈(1000,7681)} 2/q ≈ 0.49、平方开销已有 handoff 可付 ⇒ 仍可行，且筛维数从 ~970 个素数降到 168 个。**这是值得优先尝试的替代参数**。

## 四、剩余的核心引理（真正的数学内容）
`(★) ∀ n even, 4 ≤ n ⇒ n ≤ B ⇒ ∃ p prime ≤ n-2, (n-p) 无 < z 的素因子`，z = 7681（r=4）/ 42043（r=14）。
证明路线（按可行性排序）：
1. **显式下界线性筛（Buchstab）**：需要显式 π(x;q,a) 或至少对 d ≤ D 的 AP 计数；仓库只有 q ≤ 105 的显式 AP ψ 界 ⇒ 需自建 q ≤ 1000 的显式 AP 素数计数（可用 Kuznetsov/大型筛？工作量大）。
2. **加权筛**（FR-9016/9017 原计划）：A0 的线性筛下界 + 线性/平方开销 ⇒ 权为正 ⇒ FactorCap。同样卡在 A0 的下界。
3. **两维筛（Chen 型）**：把 p 的素性也筛一次；仓库有 `FiniteChen*` 有限件，但全区间版本未成。
4. 计算覆盖 + 渐近筛拼接：需要显式 N₀（当前 `FareyInitialSieveLower` 没给）。

## 五、里程碑（每个都要 lean 编译通过并发布）
- M1（本-turn 目标）：`RoughWitness.lean`：把“存在 p∈A0 使 W>0”+ 轮子条件组装成 `∃ p, Prime p ∧ 2 ≤ n-p ∧ Ω(n-p) ≤ r`；并把空区间情形 `(Ico z y).filter Nat.Prime = ∅ ⇒ W = 2` 证出来；数值不等式（B<y^{r+1}、B<z·y^r）用 norm_num 证。发布到 goldbach-ops。
- M2：`A0` 的下界筛骨架：定义筛集、证明 `S(n,z) ≥ 主项 - 误差` 的**接口引理**（误差项作为假设），使剩余工作精确定位为“显式 AP 计数”。
- M3：显式 AP 素数计数 q ≤ 1000（借鉴 `FixedApThetaHalfBudget` 的 q ≤ 105 证书 + 分块下界）。
- M4：代入得 (★)，再拼 `RoughOmega` 得任务语句，编译 ≤2MiB 单文件，claim 后 submit。

## 六、环境与命令
- 工作检出：`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\gb-mertens`（branch `goldbach/L-goldbach-finite-rough-four-fourteen/2566be18`）。
- 编译：`$env:ELAN_HOME='D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\elan-home'; $env:PATH="$env:ELAN_HOME\bin;$env:PATH"; Set-Location <repo>\lean; lake env lean Conjectures\Goldbach\<File>.lean`（cwd 必须是 lean 根）。
- 写文件：用 write 工具或 `[System.IO.File]::WriteAllText(..., UTF8Encoding($false))`（PS 5.1 的 `-Encoding utf8` 会加 BOM，Lean 报 `expected token`）。
- 依赖构建：只 build 需要的模块（`lake build Conjectures.Goldbach.FiniteWeightedSieveFactorCap` 等），不要 `lake update`。
- 发布：`goldbach-ops` 仓库（`D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\ops-repo`），新账号 `wufanghan703-commits`（token 在 `D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\.token_wufanghan703`，`$env:GH_TOKEN` 注入）。
- 提交前：静态守卫自检（无 sorry/axiom/native_decide 等），单文件 ≤ 2 MiB，module/file 用任务回执里的。
