# Bender n=3 pigeonhole counting

Kernel-verified in artifacts/bender/BenderPigeonCount.lean (lake build, 18251 jobs):

- chi_trichotomy: chi a in {1,-1,0}
- sum_chi_eq: sum_x chi(f x) = #(chi=1) - #(chi=-1)
- card_neg_one_two_mul: 2*#{chi=-1} + 1 = q (odd char)
- exists_nonsquare_notMem_of_sum_gt_one: if 1 < sum_x chi((u+2x)^2-4 f x) then exists nonsquare t outside the image

Usage: h = X^2+uX+v, t = u^2-4v; h irreducible <=> t nonsquare; g = f-h root-free <=> t not in image. So the lemma yields good parameters.

Covered: r=3 (f has three roots), since sum_u S_u = 2q forces some S_u >= 2 > 1.
Open: r = 0,1,2 (generic cubics) needs value-set structure or cubic character sums.

## 追加（r=3 子类）

- exists_gt_one_of_sum：若 sum_u g u = 2q 则存在 u 使 1 < g u。
- exists_good_of_three_roots： 有三根时存在 (u,t)，	 非平方且 	 不在 W_u 中。

两者均已随 Q2P 模块 kernel 验证（18251 jobs）。

## 追加：r=3 子类装配

- ender_three_of_direct：由 (u,t)（	 非平方、	 不在 W_u）直接构造 h = X²+uX+v（=(u²−t)/4）、g=f−h 并证不可约/无根。
- ender_three_q2_r3：用 exists_good_of_three_roots 接上，得 r=3 情形的完整分解。
- 均在 Conjectures/Goldbach/N3Q2R3.lean，lake build 18253 jobs 通过。

## 追加：r=3 无条件版

- Conjectures/Goldbach/Q2SumU.lean（sum_u_Su 入项目模块）
- ender_three_q2_r3_uncond：三根三次式在 q≡2 (mod 3) 下无条件可分解（lk build 18255 jobs）。

## r<=2 barrier (judgement)

- Counting: sum_u_Su = q(r-1); for r=3 average is 2 so pigeonhole gives S_u>1; for r<=2 average is r-1 <= 1 and the pigeonhole fails.
- Tried 'every cubic takes a square value': exhaustive for q<=53, no exception (r=0 min good-pair counts 11/35/70), but a proof needs Hasse / elliptic-curve counting (|#E-(q+1)|<=2sqrt q), absent from Mathlib.
- Status: n=3 covered for q>=11 with q=1 mod 3 (all) and q=2 mod 3 with r=3.
