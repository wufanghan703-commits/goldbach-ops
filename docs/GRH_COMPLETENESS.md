# GRH 移植完备性抽查（2026-12-11 14:05）

目的：确认 compact Alpöge 版 `lean/ResearchSupport/GRHSource`（795 文件）在“全树可编译”之外，
没有因缺件/改名而**丢主结论**。

## 方法

用脚本对两棵树做声明级对照：

- 本站：`goldbach-proofs/lean/ResearchSupport/GRHSource`（compact 版，795 文件）
- 上游 full-port：`D:\CR400BF-5033\leanenv\lp-clone\LeanPool\GeneralizedRiemannHypothesis`（803 文件）
- 提取每文件的 `theorem/lemma/def/abbrev/structure/class/instance` 名，做集合差；
  再单独比对入口文件 `Main.lean` 的定理**名字与语句**（去空白后逐字比较）。

## 结果

1. **文件级**：本站缺 9 个 LP 文件：
   - `Challenge.lean`、`Imports.lean`、`Submission.lean`（提交包装，预期缺失）
   - `Lib/PadicComparison/CrystallineFrobenius/` 下 6 个（CrystallinePeriod{Action,Maps,Square,Twist}、
     CrystallineReductionTwist、CrystallineTestReductionSquare）——该 p-adic Hodge-Tate 分支**未移植**，
     与 GRH 主结论无 import 关系（全树能编译即证明未被引用）。
   - 本站多 1 个文件：`Lib/General/NumberTheory/PlaceEmbedding.lean`。

2. **声明级**：LP 独有 1,241 个名字，其中 1,223 个位于**两棵树共有的文件**里。
   抽样（`Hall.mul_assoc`/`Hall.mul_comm`/`BorderSide`/`Data.routeWeight` 等）表明这些是
   full-port 为过编译而**细分出的小引理/中间结构**，不是本站缺失的数学内容。

3. **入口结论**：`Main.lean` 两边各 5 条定理，**名字与语句逐字一致**：

   | 定理 | 语句 |
   |---|---|
   | `LFunction_eq_zero_re` | `DirichletLZerosOnLine` |
   | `LFunction_eq_zero_re_of_isPrimitive` | `PrimitiveDirichletLZerosOnLine` |
   | `LFunction_ne_zero_of_half_lt_re` | `DirichletLNonvanishingRightOfHalf` |
   | `riemannZeta_eq_zero_re` | `RiemannZetaZerosOnLine` |
   | `riemannHypothesis` | `RiemannHypothesis` |

   结论：compact 树的**对外命题与 full-port 完全一致**，main 结论没有因缺件/改名而改变。

4. **可信度**：全树 795 文件 grep `sorry|admit|axiom`，仅 3 处命中且都是英文 docstring 里的
   "admit"（`ConnectedComponents`、`TestCohomology`、`TensorCohomology`），**代码零 sorry/axiom**；
   全树 `lake build` EXIT=0（`D:\CR400BF-5033\leanenv\full_green_check.log`）。

## 未覆盖 / 后续

- `Lib/PadicComparison/CrystallineFrobenius/`（6 文件）未移植；若论文用到该分支需另行移植。
- 本抽查只做“编译 + 声明名/入口语句”层面对照；逐条证明体等价性未验证（成本过高）。
- 抽查脚本：`D:\CR400BF-5033\leanenv\grh_audit*.py`，输出 `grh_audit.txt`。
