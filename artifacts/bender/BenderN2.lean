import Mathlib

set_option maxHeartbeats 1000000

open Polynomial

namespace BenderN2

/-- Quadratic normal form for a monic polynomial of natDegree two. -/
theorem eq_normal {q : ℕ} [Fact q.Prime] (f : Polynomial (ZMod q)) (hf : f.Monic)
    (hdeg : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have hdeg2 : f.degree ≤ (2 : WithBot ℕ) := by
    have hnat : f.natDegree ≤ 2 := by omega
    exact Polynomial.natDegree_le_iff_degree_le.mp hnat
  rw [Polynomial.eq_quadratic_of_degree_le_two hdeg2]
  have hc : f.coeff 2 = 1 := by
    have := hf.coeff_natDegree
    rwa [hdeg] at this
  rw [hc]
  simp

/-- `C a * X + C v` has degree `< 2`. -/
private lemma deg_aux {q : ℕ} [Fact q.Prime] (a v : ZMod q) :
    (C a * X + C v : Polynomial (ZMod q)).degree < (2 : WithBot ℕ) := by
  have h1 : (C a * (X : Polynomial (ZMod q))).degree ≤ (1 : WithBot ℕ) := by
    calc (C a * X).degree ≤ (C a).degree + X.degree := Polynomial.degree_mul_le ..
      _ ≤ (0 : WithBot ℕ) + 1 := by
            refine add_le_add Polynomial.degree_C_le ?_
            rw [Polynomial.degree_X]
      _ = 1 := by norm_num
  have h2 : (C v : Polynomial (ZMod q)).degree ≤ (1 : WithBot ℕ) :=
    le_trans Polynomial.degree_C_le (by norm_num)
  have h3 : (C a * X + C v).degree ≤ max (C a * X).degree (C v).degree :=
    Polynomial.degree_add_le ..
  have h4 : max (C a * X).degree (C v).degree ≤ (1 : WithBot ℕ) := max_le h1 h2
  exact lt_of_le_of_lt (le_trans h3 h4) (by norm_num)

/-- Bender's two-irreducibles lemma for `n = 2`, over every odd prime field. -/
theorem bender_two {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (f : Polynomial (ZMod q))
    (hf : f.Monic) (hdeg : f.natDegree = 2) :
    ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 2 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 1 ∧ f = g + h := by
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  haveI : NeZero q := ⟨hqpos.ne'⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hq2
  obtain ⟨y, hy⟩ := FiniteField.exists_nonsquare (F := ZMod q) hchar
  set a : ZMod q := f.coeff 1 with ha
  set c : ZMod q := f.coeff 0 with hc
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq2dvd : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp (by simpa using h)
    have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq2dvd
    have hq2' : 2 ≤ q := (Fact.out : q.Prime).two_le
    omega
  have h4 : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  set v : ZMod q := ((a - 1) ^ 2 - y) * (4 : ZMod q)⁻¹ with hv
  let g : Polynomial (ZMod q) := X ^ 2 + C (a - 1) * X + C v
  let h : Polynomial (ZMod q) := X + C (c - v)
  have hg_eq : g = X ^ 2 + (C (a - 1) * X + C v) := by
    simp only [g, add_assoc]
  have hvardeg : (C (a - 1) * X + C v : Polynomial (ZMod q)).degree < (2 : WithBot ℕ) :=
    deg_aux (a - 1) v
  have hgm : g.Monic := by
    rw [hg_eq]
    exact Polynomial.monic_X_pow_add hvardeg
  have hgdeg : g.degree = (2 : WithBot ℕ) := by
    rw [hg_eq]
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact hvardeg)]
    exact Polynomial.degree_X_pow 2
  have hgn : g.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hgdeg
  have hgi : Irreducible g := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [hgn]; decide
    · intro x hx
      have hroot : x ^ 2 + (a - 1) * x + v = 0 := by
        simpa [Polynomial.IsRoot, g, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hx
      have hv4 : (4 : ZMod q) * v = (a - 1) ^ 2 - y := by
        rw [hv]
        field_simp
      have key : (2 * x + (a - 1)) ^ 2 = y := by
        linear_combination (4 : ZMod q) * hroot - hv4
      exact hy ⟨2 * x + (a - 1), by simpa [pow_two] using key.symm⟩
  refine ⟨g, h, hgm, hgi, hgn, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.monic_X_add_C (c - v)
  · exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C (c - v))
  · exact Polynomial.natDegree_X_add_C (c - v)
  · rw [eq_normal f hf hdeg]
    ext k
    simp only [g, h]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> simp <;> ring
    · have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk1' : ¬ (1 = k) := by omega
      have hk2 : k ≠ 2 := by omega
      simp [hk0, hk1, hk1', hk2]

end BenderN2

#check BenderN2.bender_two
#check BenderN2.eq_normal

namespace BenderN2

/-- The `n = 2` slice of the frozen Bender statement: `Q = 0` works. -/
theorem bender_two_statement :
    ∃ Q : ℕ, ∀ q : ℕ, Q < q → Nat.Prime q → q ≠ 2 →
      ∀ f : Polynomial (ZMod q), f.Monic → f.natDegree = 2 →
        ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 2 ∧
          h.Monic ∧ Irreducible h ∧ h.natDegree = 1 ∧ f = g + h := by
  refine ⟨0, ?_⟩
  intro q _hQ hq hq2 f hf hdeg
  haveI : Fact q.Prime := ⟨hq⟩
  exact bender_two hq2 f hf hdeg

end BenderN2

#check BenderN2.bender_two_statement