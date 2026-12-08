# Bender Q2：数对计数与 Lemma A（∑ χ(w²−D) = −1）

`artifacts/bender/BenderQ2Sum.lean`（`lake env lean` exit 0，Lean 4.36.0 + Mathlib fc4f59e5）：

- `BenderQ2Sum.two_ne_zero_of_ringChar_ne_two`：`ringChar F ≠ 2 → (2:F) ≠ 0`。
- `BenderQ2Sum.card_pairs`：`Nat.card {p : F×F // p.2² = p.1² − D} = q − 1`（D≠0），经
  `(w,y) ↦ w−y` 的双射到 `F^×`（逆 `w=(u+D/u)/2`）。
- **`BenderQ2Sum.sum_chi_sq_sub`（Lemma A）**：`∑ w, quadraticChar F (w²−D) = −1`（D≠0）。

用法：与 `BenderQ2Weil.exists_neg_one_not_mem` 合成 `Σ_u S_u = q(r−1)`，再接 q≡2 片鸽笼。

环境：`D:\CR400BF-5033\leanenv\q2sum.lean`（源）、`lake env lean` 在 `goldbach-proofs\lean` 下运行。
