import Conjectures.Goldbach.B13XDrift

/-!
# b13: quantitative row-count drift of `X n`

The difference `X (n+2j) \ X n` splits into

* rows with `a*b ≤ n`: these can only be new rows above the old upper bound
  `B1 n`, so there are at most `(B1 (n+2j) - B1 n) * n` of them;
* rows with `n < a*b ≤ n+2j`: for each `a` the map `b ↦ a*b` injects the
  admissible `b`'s into the interval `(n, n+2j]`, so each `a` contributes at
  most `2j` rows.

This is the quantitative companion of `B13XDrift.InX_drift_left/right`.
-/

open Finset

namespace B13XDriftCount

open B13XDrift

/-- For fixed `a > 0`, at most `m - n` values of `b` satisfy `n < a*b ≤ m`
inside the range `n/a < b ≤ m/a`. -/
theorem fiber_card_le {n m a : ℕ} (ha : 0 < a) :
    (((Finset.Ioc (n / a) (m / a)).filter (fun b => n < a * b ∧ a * b ≤ m)).card) ≤ m - n := by
  set T : Finset ℕ := (Finset.Ioc (n / a) (m / a)).filter (fun b => n < a * b ∧ a * b ≤ m) with hT
  have hinj : ∀ b₁ ∈ T, ∀ b₂ ∈ T, a * b₁ = a * b₂ → b₁ = b₂ := by
    intro b₁ _ b₂ _ h
    exact Nat.mul_left_cancel ha h
  have himg : T.image (fun b => a * b) ⊆ Finset.Ioc n m := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨b, hb, rfl⟩ := ht
    rw [hT, Finset.mem_filter] at hb
    exact Finset.mem_Ioc.mpr ⟨hb.2.1, hb.2.2⟩
  calc T.card = (T.image (fun b => a * b)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ioc n m).card := Finset.card_le_card himg
    _ = m - n := by simp

/-- Quantitative drift bound for the `X` row set. -/
theorem drift_card_le {U B1 Lcap : ℕ → ℕ} (hU : Monotone U) (hB1 : Monotone B1)
    (hL : Monotone Lcap) (n j : ℕ) :
    ((Xf U B1 Lcap (n + 2 * j)) \ (Xf U B1 Lcap n)).card
      ≤ (B1 (n + 2 * j) - B1 n) * n + (B1 (n + 2 * j) - U (n + 2 * j)) * (2 * j) := by
  set m : ℕ := n + 2 * j with hm
  have hnm : n ≤ m := by omega
  let Lset : Finset (ℕ × ℕ) := (Finset.Ioc (B1 n) (B1 m)) ×ˢ (Finset.Icc 1 n)
  let Hset : Finset (ℕ × ℕ) := (Finset.Ioc (U m) (B1 m)).biUnion
    (fun a => ((Finset.Ioc (n / a) (m / a)).filter (fun b => n < a * b ∧ a * b ≤ m)).image
      (fun b => (a, b)))
  have hsub : (Xf U B1 Lcap m \ Xf U B1 Lcap n) ⊆ Lset ∪ Hset := by
    intro i hi
    rcases i with ⟨a, b⟩
    have hi_mem : (a, b) ∈ Xf U B1 Lcap m := (Finset.mem_sdiff.mp hi).1
    have hi_not : (a, b) ∉ Xf U B1 Lcap n := (Finset.mem_sdiff.mp hi).2
    have him : InX U B1 Lcap m (a, b) := (B13XDrift.mem_Xf_iff U B1 Lcap m (a, b)).mp hi_mem
    have hin : ¬ InX U B1 Lcap n (a, b) :=
      fun h => hi_not ((B13XDrift.mem_Xf_iff U B1 Lcap n (a, b)).mpr h)
    have haU : U m < a := him.1
    have haB : a ≤ B1 m := him.2.1
    have hb1 : 1 ≤ b := him.2.2.1.1
    have hb2 : b ≤ m := him.2.2.1.2
    have hLc : Lcap m < a * b := him.2.2.2.1
    have hle : a * b ≤ m := him.2.2.2.2
    have ha_pos : 0 < a := by omega
    by_cases hcase : a * b ≤ n
    · have hB1n : B1 n < a := by
        by_contra hcon
        push_neg at hcon
        exact hin ⟨lt_of_le_of_lt (hU hnm) haU, hcon,
          ⟨hb1, le_trans (Nat.le_mul_of_pos_left b ha_pos) hcase⟩,
          ⟨lt_of_le_of_lt (hL hnm) hLc, hcase⟩⟩
      refine Finset.mem_union.mpr (Or.inl ?_)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Ioc.mpr ⟨hB1n, haB⟩, Finset.mem_Icc.mpr ⟨hb1, by nlinarith⟩⟩
    · push_neg at hcase
      have hb_gt : n / a < b := by
        rw [Nat.div_lt_iff_lt_mul ha_pos]
        exact Nat.lt_of_lt_of_le hcase (le_of_eq (Nat.mul_comm a b))
      have hb_div : b ≤ m / a := by
        rw [Nat.le_div_iff_mul_le ha_pos]
        simpa [Nat.mul_comm] using hle
      refine Finset.mem_union.mpr (Or.inr ?_)
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ioc.mpr ⟨haU, haB⟩, ?_⟩
      exact Finset.mem_image.mpr
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hb_gt, hb_div⟩, ⟨hcase, hle⟩⟩, rfl⟩
  have hLcard : Lset.card = (B1 m - B1 n) * n := by
    simp [Lset, Finset.card_product]
  have hHle : Hset.card ≤ (B1 m - U m) * (2 * j) := by
    calc Hset.card ≤ ∑ a ∈ Finset.Ioc (U m) (B1 m),
          (((Finset.Ioc (n / a) (m / a)).filter (fun b => n < a * b ∧ a * b ≤ m)).image
            (fun b => (a, b))).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Ioc (U m) (B1 m), (2 * j) := by
        refine Finset.sum_le_sum ?_
        intro a ha
        rw [Finset.mem_Ioc] at ha
        have ha_pos : 0 < a := by omega
        have hcard : (((Finset.Ioc (n / a) (m / a)).filter (fun b => n < a * b ∧ a * b ≤ m)).image
            (fun b => (a, b))).card
            = ((Finset.Ioc (n / a) (m / a)).filter (fun b => n < a * b ∧ a * b ≤ m)).card := by
          apply Finset.card_image_of_injOn
          intro b₁ _ b₂ _ h
          exact congrArg Prod.snd h
        rw [hcard]
        have hf := fiber_card_le (n := n) (m := m) (a := a) ha_pos
        omega
      _ = (B1 m - U m) * (2 * j) := by simp
  calc (Xf U B1 Lcap m \ Xf U B1 Lcap n).card
      ≤ (Lset ∪ Hset).card := Finset.card_le_card hsub
    _ ≤ Lset.card + Hset.card := Finset.card_union_le _ _
    _ ≤ (B1 m - B1 n) * n + (B1 m - U m) * (2 * j) := by omega