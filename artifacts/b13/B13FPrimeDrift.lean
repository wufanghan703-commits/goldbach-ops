import Mathlib

/-!
# b13: drift of the prime-factor part of the row weight

`FPrime P m = ∑ x ∈ divisorsAntidiagonal m,
   (μ x.1 - (if x.1 ≤ P then μ x.1 else 0)) *
     (if P < x.2 ∧ x.2.Prime then Λ x.2 else 0)`.

Changing `P` only moves which primes are kept: outside the window of either
coordinate the summand is unchanged, so the drift costs at most
`4 (Q - P) log m`.
-/

open Finset

namespace B13FPrimeDrift

set_option maxHeartbeats 2000000

/-- The prime-factor part of the row weight, in statement-compatible form. -/
noncomputable def FPrime (P m : ℕ) : ℝ :=
  ∑ x ∈ Nat.divisorsAntidiagonal m,
    ((ArithmeticFunction.moebius x.1 : ℝ) -
        (if x.1 ≤ P then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) *
      (if P < x.2 ∧ x.2.Prime then (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0)

/-- Each summand is bounded by `log m`. -/
lemma abs_term_le_log {P m : ℕ} (hm : 0 < m) {x : ℕ × ℕ}
    (hx : x ∈ Nat.divisorsAntidiagonal m) :
    |((ArithmeticFunction.moebius x.1 : ℝ) -
        (if x.1 ≤ P then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) *
      (if P < x.2 ∧ x.2.Prime then (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0)|
      ≤ Real.log m := by
  have hx' : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hx1 : 1 ≤ x.1 := by
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · rw [h, Nat.zero_mul] at hx'; omega
    · exact h
  have hx2 : 1 ≤ x.2 := by
    rcases Nat.eq_zero_or_pos x.2 with h | h
    · rw [h, Nat.mul_zero] at hx'; omega
    · exact h
  have hfac : |((ArithmeticFunction.moebius x.1 : ℝ) -
      (if x.1 ≤ P then (ArithmeticFunction.moebius x.1 : ℝ) else 0))| ≤ 1 := by
    by_cases h : x.1 ≤ P
    · rw [if_pos h]; simp
    · rw [if_neg h]
      have h1 : |(ArithmeticFunction.moebius x.1 : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := x.1)
        exact_mod_cast this
      simpa using h1
  have hlam : |(if P < x.2 ∧ x.2.Prime then
      (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0)| ≤ Real.log m := by
    by_cases h : P < x.2 ∧ x.2.Prime
    · rw [if_pos h]
      have hlog : (ArithmeticFunction.vonMangoldt x.2 : ℝ) ≤ Real.log (x.2 : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hxlog : Real.log (x.2 : ℝ) ≤ Real.log (m : ℝ) := by
        have hle : x.2 ≤ m := by
          calc x.2 = 1 * x.2 := (one_mul x.2).symm
            _ ≤ x.1 * x.2 := Nat.mul_le_mul_right x.2 hx1
            _ = m := hx'
        exact Real.log_le_log (by exact_mod_cast hx2) (by exact_mod_cast hle)
      have hnonneg : 0 ≤ ArithmeticFunction.vonMangoldt x.2 :=
        ArithmeticFunction.vonMangoldt_nonneg
      exact le_trans (le_of_eq (abs_of_nonneg hnonneg)) (le_trans hlog hxlog)
    · rw [if_neg h, abs_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  set a : ℝ := (ArithmeticFunction.moebius x.1 : ℝ) -
    (if x.1 ≤ P then (ArithmeticFunction.moebius x.1 : ℝ) else 0) with ha
  set b : ℝ := (if P < x.2 ∧ x.2.Prime then
    (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0) with hb
  change |a * b| ≤ Real.log m
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * Real.log m := mul_le_mul hfac hlam (abs_nonneg b) zero_le_one
    _ = Real.log m := one_mul _

/-- Drift of the prime-factor part when the window endpoint moves. -/
theorem abs_FPrime_sub_le {P Q m : ℕ} (hPQ : P ≤ Q) (hm : 0 < m) :
    |FPrime P m - FPrime Q m| ≤ 4 * ((Q - P : ℕ) : ℝ) * Real.log m := by
  classical
  let S := Nat.divisorsAntidiagonal m
  let W : Finset (ℕ × ℕ) :=
    S.filter (fun x => (P < x.2 ∧ x.2 ≤ Q) ∨ (P < x.1 ∧ x.1 ≤ Q))
  let tP : ℕ × ℕ → ℝ := fun x =>
    ((ArithmeticFunction.moebius x.1 : ℝ) -
        (if x.1 ≤ P then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) *
      (if P < x.2 ∧ x.2.Prime then (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0)
  let tQ : ℕ × ℕ → ℝ := fun x =>
    ((ArithmeticFunction.moebius x.1 : ℝ) -
        (if x.1 ≤ Q then (ArithmeticFunction.moebius x.1 : ℝ) else 0)) *
      (if Q < x.2 ∧ x.2.Prime then (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0)
  have hzero : ∀ x ∈ S, x ∉ W → tP x - tQ x = 0 := by
    intro x hxS hxW
    have hn1 : ¬ (P < x.2 ∧ x.2 ≤ Q) := fun h => hxW (Finset.mem_filter.mpr ⟨hxS, Or.inl h⟩)
    have hn2 : ¬ (P < x.1 ∧ x.1 ≤ Q) := fun h => hxW (Finset.mem_filter.mpr ⟨hxS, Or.inr h⟩)
    by_cases hA : x.1 ≤ P
    · have hB : x.1 ≤ Q := le_trans hA hPQ
      simp only [tP, tQ, if_pos hA, if_pos hB, sub_self, zero_mul, sub_zero]
    · have hPx1 : P < x.1 := lt_of_not_ge hA
      have hnQ : ¬ x.1 ≤ Q := fun h => hn2 ⟨hPx1, h⟩
      have hQx1 : Q < x.1 := lt_of_not_ge hnQ
      have hnA : ¬ x.1 ≤ P := hA
      by_cases h2P : x.2 ≤ P
      · have hK1 : ¬ (P < x.2 ∧ x.2.Prime) := fun h => absurd h.1 (by omega)
        have hK2 : ¬ (Q < x.2 ∧ x.2.Prime) := fun h => absurd h.1 (by omega)
        simp only [tP, tQ, if_neg hnA, if_neg hnQ, if_neg hK1, if_neg hK2, mul_zero, sub_zero]
      · have hPx2 : P < x.2 := lt_of_not_ge h2P
        have hnQ2 : ¬ x.2 ≤ Q := fun h => hn1 ⟨hPx2, h⟩
        have h2Q : Q < x.2 := lt_of_not_ge hnQ2

        by_cases hp : x.2.Prime
        · have hT : (if P < x.2 ∧ x.2.Prime then
              (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0) =
            (if Q < x.2 ∧ x.2.Prime then
              (ArithmeticFunction.vonMangoldt x.2 : ℝ) else 0) := by
            rw [if_pos ⟨hPx2, hp⟩, if_pos ⟨h2Q, hp⟩]
          simp only [tP, tQ, if_neg hnA, if_neg hnQ, sub_zero]
          rw [hT, sub_self]
        · have hK1 : ¬ (P < x.2 ∧ x.2.Prime) := fun h => hp h.2
          have hK2 : ¬ (Q < x.2 ∧ x.2.Prime) := fun h => hp h.2
          simp only [tP, tQ, if_neg hnA, if_neg hnQ, if_neg hK1, if_neg hK2, mul_zero, sub_zero]
  have hbound : ∀ x ∈ S, x ∈ W → |tP x - tQ x| ≤ 2 * Real.log m := by
    intro x hxS hxW
    have h1 : |tP x| ≤ Real.log m := by
      simpa only [tP] using abs_term_le_log (P := P) hm hxS
    have h2 : |tQ x| ≤ Real.log m := by
      simpa only [tQ] using abs_term_le_log (P := Q) hm hxS
    have hdiff : |tP x - tQ x| ≤ |tP x| + |tQ x| := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [le_abs_self (tP x), neg_le_abs (tQ x)]
      · linarith [le_abs_self (tQ x), neg_le_abs (tP x)]
    linarith
  have hcardW : W.card ≤ 2 * (Q - P) := by
    have hWsub : W ⊆ (S.filter (fun x => P < x.2 ∧ x.2 ≤ Q)) ∪
        (S.filter (fun x => P < x.1 ∧ x.1 ≤ Q)) := by
      intro x hx
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      rcases (Finset.mem_filter.mp hx).2 with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hxS, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hxS, h⟩))
    have h1 : (S.filter (fun x => P < x.2 ∧ x.2 ≤ Q)).card ≤ Q - P := by
      have hmaps : Set.MapsTo (fun x : ℕ × ℕ => x.2) ↑(S.filter (fun x => P < x.2 ∧ x.2 ≤ Q))
          ↑(Finset.Ioc P Q) := by
        intro x hx
        exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hx).2
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.2) ↑(S.filter (fun x => P < x.2 ∧ x.2 ≤ Q)) := by
        intro x hx y hy hxy
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hx1 : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hxS).1
        have hy1 : y.1 * y.2 = m := (Nat.mem_divisorsAntidiagonal.mp hyS).1
        have hpos : 0 < x.2 := lt_of_le_of_lt (Nat.zero_le P) (Finset.mem_filter.mp hx).2.1
        have hxy2 : x.2 = y.2 := hxy
        have hmul : x.1 * x.2 = y.1 * x.2 := by rw [hx1, hxy2, ← hy1]
        have hxy1 : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right hpos hmul
        exact Prod.ext hxy1 hxy
      have := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.2) hmaps hinj
      simpa using this
    have h2 : (S.filter (fun x => P < x.1 ∧ x.1 ≤ Q)).card ≤ Q - P := by
      have hmaps : Set.MapsTo (fun x : ℕ × ℕ => x.1) ↑(S.filter (fun x => P < x.1 ∧ x.1 ≤ Q))
          ↑(Finset.Ioc P Q) := by
        intro x hx
        exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hx).2
      have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1) ↑(S.filter (fun x => P < x.1 ∧ x.1 ≤ Q)) := by
        intro x hx y hy hxy
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
        have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
        have hx1 : x.1 * x.2 = m := (Nat.mem_divisorsAntidiagonal.mp hxS).1
        have hy1 : y.1 * y.2 = m := (Nat.mem_divisorsAntidiagonal.mp hyS).1
        have hpos : 0 < x.1 := lt_of_le_of_lt (Nat.zero_le P) (Finset.mem_filter.mp hx).2.1
        have hxy1 : x.1 = y.1 := hxy
        have hmul : x.1 * x.2 = x.1 * y.2 := by rw [hx1, hxy1, ← hy1]
        have hxy2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hpos hmul
        exact Prod.ext hxy hxy2
      have := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.1) hmaps hinj
      simpa using this
    calc W.card ≤ ((S.filter (fun x => P < x.2 ∧ x.2 ≤ Q)) ∪
          (S.filter (fun x => P < x.1 ∧ x.1 ≤ Q))).card := Finset.card_le_card hWsub
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ (Q - P) + (Q - P) := by omega
      _ = 2 * (Q - P) := by ring
  have hF : FPrime P m - FPrime Q m = ∑ x ∈ S, (tP x - tQ x) := by
    rw [FPrime, FPrime, ← Finset.sum_sub_distrib]
  calc |FPrime P m - FPrime Q m|
      = |∑ x ∈ S, (tP x - tQ x)| := by rw [hF]
    _ ≤ ∑ x ∈ S, |tP x - tQ x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ W, |tP x - tQ x| := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro x hxS hxW
        rw [hzero x hxS hxW, abs_zero]
    _ ≤ ∑ x ∈ W, (2 * Real.log m) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        exact hbound x (Finset.mem_filter.mp hx).1 hx
    _ = (W.card : ℝ) * (2 * Real.log m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((Q - P : ℕ) : ℝ)) * (2 * Real.log m) := by
        have hc : (W.card : ℝ) ≤ 2 * ((Q - P : ℕ) : ℝ) := by exact_mod_cast hcardW
        have hlog : 0 ≤ 2 * Real.log m := by
          have : (0:ℝ) ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
          linarith
        exact mul_le_mul_of_nonneg_right hc hlog
    _ = 4 * ((Q - P : ℕ) : ℝ) * Real.log m := by ring

end B13FPrimeDrift