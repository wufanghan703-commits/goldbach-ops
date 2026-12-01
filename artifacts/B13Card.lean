import Mathlib

/-!
# 除数反对角线的基数界

`Nat.divisorsAntidiagonal m` 的基数不超过 `m + 1`（`m = 0` 时为空集）。
证明：`(a,b) ↦ a` 单射到 `range (m+1)`。
-/

noncomputable section
open Finset

theorem card_divisorsAntidiagonal_le (m : ℕ) : (Nat.divisorsAntidiagonal m).card ≤ m + 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [Nat.divisorsAntidiagonal_zero]
    simp
  · have hcard : (Nat.divisorsAntidiagonal m).card ≤ (Finset.range (m + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.1) ?_ ?_
      · intro x hx
        obtain ⟨hxmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        have hx2 : 0 < x.2 := by
          rcases Nat.eq_zero_or_pos x.2 with h | h
          · rw [h, Nat.mul_zero] at hxmul
            exact absurd hxmul.symm (Nat.pos_iff_ne_zero.mp hm)
          · exact h
        have hx1 : x.1 ≤ m := by
          have h1 : x.1 * 1 ≤ x.1 * x.2 := Nat.mul_le_mul_left _ hx2
          simpa using h1.trans_eq hxmul
        simp only [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le hx1
      · intro x hx y hy hxy
        change x.1 = y.1 at hxy
        obtain ⟨hxmul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        obtain ⟨hymul, -⟩ := Nat.mem_divisorsAntidiagonal.mp hy
        have hx1pos : 0 < x.1 := by
          rcases Nat.eq_zero_or_pos x.1 with h | h
          · rw [h, Nat.zero_mul] at hxmul
            exact absurd hxmul.symm (Nat.pos_iff_ne_zero.mp hm)
          · exact h
        have hy1pos : 0 < y.1 := by
          rwa [← hxy]
        have h2 : x.1 * x.2 = y.1 * y.2 := by rw [hxmul, hymul]
        rw [hxy] at h2
        have h3 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hy1pos h2
        exact Prod.ext hxy h3
    simpa [Finset.card_range] using hcard
