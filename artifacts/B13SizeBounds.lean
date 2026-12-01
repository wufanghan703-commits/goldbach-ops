import Conjectures.Goldbach.B13Defs

/-!
# B13：各分量的范数上界（三角不等式层）

把 `insideHigh`/`outsideHigh` 的每一项拆成范数乘积之和。这些界不是 o(n)，
但它们是任何解析估计的第一层。`ite` 分支的判定是 `insideDecision`/`outside`
这类显式证明，所以引理把 `Decidable` 实例与分支值都作为显式参数。
-/

noncomputable section
open scoped BigOperators

namespace B13

/-- `if p then a else 0` 的范数不超过 `‖a‖`（显式 decidable 实例与分支值）。 -/
theorem norm_ite_zero_le {p : Prop} (d : Decidable p) (a : ℂ) :
    ‖(@ite ℂ p d a 0)‖ ≤ ‖a‖ := by
  cases d with
  | isTrue h => simp [h]
  | isFalse h => simp [h]

/-- `insideHigh` 的范数上界：按项拆成范数乘积之和。 -/
theorem norm_insideHigh_le (n : ℕ) :
    ‖insideHigh n‖ ≤
      ∑ i ∈ (X n).filter (fun i => u i ≤ expandedCap n),
      ∑ j ∈ (longHigh n).filter (fun j => vh j ≤ expandedCap n),
        ‖w n i‖ * (|μ j.1| * ‖(FPrime (PR n) j.2.2 : ℂ)‖) *
          ‖(symmetric n (u i) (vh j) (K n / j.2.2) : ℂ)‖ := by
  unfold insideHigh
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro i hi
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro j hj
  have hle := norm_ite_zero_le
    (p := inside (keepSquare keepHigh) n (u i) (vh j))
    (insideDecision (keepSquare keepHigh) n (u i) (vh j))
    (w n i * ((-(μ j.1 : ℂ)) * (FPrime (PR n) j.2.2 : ℂ)) *
      (symmetric n (u i) (vh j) (K n / j.2.2) : ℂ))
  refine hle.trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_real]
  exact le_rfl

/-- `outsideHigh` 的范数上界。 -/
theorem norm_outsideHigh_le (n : ℕ) :
    ‖outsideHigh n‖ ≤
      ∑ i ∈ clipSquare n (clipTarget n (X n) u) u,
      ∑ j ∈ clipSquare n (clipTarget n (longHigh n) vh) vh,
        ‖w n i‖ * (|μ j.1| * ‖(FPrime (PR n) j.2.2 : ℂ)‖) *
          ‖(integral n (u i) (vh j) (K n / j.2.2) : ℂ)‖ := by
  unfold outsideHigh
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro i hi
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum ?_
  intro j hj
  have hle := norm_ite_zero_le
    (p := outside n (u i) (vh j))
    (Classical.propDecidable _)
    (w n i * ((-(μ j.1 : ℂ)) * (FPrime (PR n) j.2.2 : ℂ)) *
      (integral n (u i) (vh j) (K n / j.2.2) : ℂ))
  refine hle.trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_real]
  exact le_rfl

end B13
