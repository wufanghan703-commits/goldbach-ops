import json
from fractions import Fraction

SRC = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\sp17_cert.json"
OUT = r"D:\CR400BF-5033\deepseek1\agent-home\goldbach-env\artifacts\SquarePacking46756.lean"

def F(s):
    return Fraction(s)

def lean_rat(q):
    """Render a Fraction as a Lean real literal of the form (num / den : ℝ)."""
    if q.denominator == 1:
        return "(%d : \u211d)" % q.numerator
    return "((%d) / (%d) : \u211d)" % (q.numerator, q.denominator)

def lean_rat_p(q):
    """Parenthesised form usable as a function argument."""
    if q.denominator == 1:
        return "(%d : \u211d)" % q.numerator
    return "((%d) / (%d) : \u211d)" % (q.numerator, q.denominator)

data = json.load(open(SRC, encoding="utf-8"))
side = F(data["side"])
sq = data["squares"]
pairs = data["pairs"]
assert len(sq) == 17, len(sq)
assert len(pairs) == 136, len(pairs)

xs = [F(s["x"]) for s in sq]
ys = [F(s["y"]) for s in sq]
as_ = [F(s["a"]) for s in sq]
bs = [F(s["b"]) for s in sq]

# sanity: unit norms and containment
for i in range(17):
    assert as_[i] ** 2 + bs[i] ** 2 == 1, i
    assert abs(as_[i]) + abs(bs[i]) <= 2 * xs[i], i
    assert 2 * xs[i] >= abs(as_[i]) + abs(bs[i]), i
    assert 2 * ys[i] >= abs(as_[i]) + abs(bs[i]), i
    assert 2 * (side - ys[i]) >= abs(as_[i]) + abs(bs[i]), i
    assert 2 * (side - xs[i]) >= abs(as_[i]) + abs(bs[i]), i

L = []
w = L.append

w("import Mathlib.Tactic")
w("")
w("set_option maxHeartbeats 4000000")
w("")
w("namespace Sq17Witness46756")
w("")
w("/-- Unit squares with arbitrary rotations, as used by the square-packing desk. -/")
w("abbrev inside (x y a b X Y : ℝ) : Prop :=")
w("  |a * (X - x) + b * (Y - y)| < 1 / 2 ∧ |(-b) * (X - x) + a * (Y - y)| < 1 / 2")
w("")
w("/-- `Fits s` : 17 rotated unit squares, pairwise interior-disjoint, inside the square of side `s`. -/")
w("def Fits (s : ℝ) : Prop :=")
w("  0 ≤ s ∧ ∃ x y a b : Fin 17 → ℝ,")
w("    (∀ i, a i ^ 2 + b i ^ 2 = 1 ∧ |a i| + |b i| ≤ 2 * x i ∧ |a i| + |b i| ≤ 2 * (s - x i) ∧")
w("      |a i| + |b i| ≤ 2 * y i ∧ |a i| + |b i| ≤ 2 * (s - y i)) ∧")
w("    (∀ i j, i ≠ j → ∀ X Y, inside (x i) (y i) (a i) (b i) X Y →")
w("      ¬ inside (x j) (y j) (a j) (b j) X Y)")
w("")
w("lemma abs_lin_lt {A B u v : ℝ} (hAB : 0 < |A| + |B|) (hu : |u| < 1 / 2) (hv : |v| < 1 / 2) :")
w("    |A * u + B * v| < (|A| + |B|) / 2 := by")
w("  have h1 : |A * u + B * v| ≤ |A| * |u| + |B| * |v| := by")
w("    calc |A * u + B * v| ≤ |A * u| + |B * v| := abs_add_le _ _")
w("      _ = |A| * |u| + |B| * |v| := by rw [abs_mul, abs_mul]")
w("  have h2 : |A| * |u| + |B| * |v| < (|A| + |B|) / 2 := by")
w("    rcases lt_or_eq_of_le (abs_nonneg A) with hA | hA")
w("    · have p : |A| * |u| < |A| * (1 / 2) := mul_lt_mul_of_pos_left hu hA")
w("      have q : |B| * |v| ≤ |B| * (1 / 2) :=")
w("        mul_le_mul_of_nonneg_left (le_of_lt hv) (abs_nonneg B)")
w("      linarith")
w("    · have hB : 0 < |B| := by")
w("        have hpos := hAB")
w("        rw [hA] at hpos")
w("        linarith")
w("      have q : |B| * |v| < |B| * (1 / 2) := mul_lt_mul_of_pos_left hv hB")
w("      nlinarith [hA, q]")
w("  linarith")
w("")
w("/-- Two rotated unit squares whose centres are separated by `w` cannot both contain the same point:")
w("a signed edge normal separates the projections whenever the projection radii fit in `w`. -/")
w("lemma sep {a b c d w1 w2 x1 y1 x2 y2 X Y : ℝ}")
w("    (hu : |a * (X - x1) + b * (Y - y1)| < 1 / 2)")
w("    (hv : |-b * (X - x1) + a * (Y - y1)| < 1 / 2)")
w("    (hu' : |c * (X - x2) + d * (Y - y2)| < 1 / 2)")
w("    (hv' : |-d * (X - x2) + c * (Y - y2)| < 1 / 2)")
w("    (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1) (hw : w1 ^ 2 + w2 ^ 2 = 1)")
w("    (hkey : (|a * w1 + b * w2| + |-b * w1 + a * w2|) / 2 +")
w("        (|c * w1 + d * w2| + |-d * w1 + c * w2|) / 2 ≤ w1 * (x2 - x1) + w2 * (y2 - y1)) :")
w("    False := by")
w("  have hAB2 : (a * w1 + b * w2) ^ 2 + (-b * w1 + a * w2) ^ 2 = 1 := by")
w("    have e : (a * w1 + b * w2) ^ 2 + (-b * w1 + a * w2) ^ 2")
w("        = (a ^ 2 + b ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring")
w("    rw [e, h1, hw]")
w("    norm_num")
w("  have hCD2 : (c * w1 + d * w2) ^ 2 + (-d * w1 + c * w2) ^ 2 = 1 := by")
w("    have e : (c * w1 + d * w2) ^ 2 + (-d * w1 + c * w2) ^ 2")
w("        = (c ^ 2 + d ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring")
w("    rw [e, h2, hw]")
w("    norm_num")
w("  have hA : 0 < |a * w1 + b * w2| + |-b * w1 + a * w2| := by")
w("    by_contra h")
w("    push Not at h")
w("    have hA0 : a * w1 + b * w2 = 0 := by")
w("      have hz : |a * w1 + b * w2| = 0 :=")
w("        le_antisymm (by linarith [abs_nonneg (-b * w1 + a * w2)]) (abs_nonneg _)")
w("      exact abs_eq_zero.mp hz")
w("    have hB0 : -b * w1 + a * w2 = 0 := by")
w("      have hz : |-b * w1 + a * w2| = 0 :=")
w("        le_antisymm (by linarith [abs_nonneg (a * w1 + b * w2)]) (abs_nonneg _)")
w("      exact abs_eq_zero.mp hz")
w("    rw [hA0, hB0] at hAB2")
w("    norm_num at hAB2")
w("  have hC : 0 < |c * w1 + d * w2| + |-d * w1 + c * w2| := by")
w("    by_contra h")
w("    push Not at h")
w("    have hA0 : c * w1 + d * w2 = 0 := by")
w("      have hz : |c * w1 + d * w2| = 0 :=")
w("        le_antisymm (by linarith [abs_nonneg (-d * w1 + c * w2)]) (abs_nonneg _)")
w("      exact abs_eq_zero.mp hz")
w("    have hB0 : -d * w1 + c * w2 = 0 := by")
w("      have hz : |-d * w1 + c * w2| = 0 :=")
w("        le_antisymm (by linarith [abs_nonneg (c * w1 + d * w2)]) (abs_nonneg _)")
w("      exact abs_eq_zero.mp hz")
w("    rw [hA0, hB0] at hCD2")
w("    norm_num at hCD2")
w("  have h1id : (a * w1 + b * w2) * (a * (X - x1) + b * (Y - y1)) +")
w("      (-b * w1 + a * w2) * (-b * (X - x1) + a * (Y - y1)) = w1 * (X - x1) + w2 * (Y - y1) := by")
w("    linear_combination (w1 * (X - x1) + w2 * (Y - y1)) * h1")
w("  have h2id : (c * w1 + d * w2) * (c * (X - x2) + d * (Y - y2)) +")
w("      (-d * w1 + c * w2) * (-d * (X - x2) + c * (Y - y2)) = w1 * (X - x2) + w2 * (Y - y2) := by")
w("    linear_combination (w1 * (X - x2) + w2 * (Y - y2)) * h2")
w("  have hb1 : |w1 * (X - x1) + w2 * (Y - y1)| <")
w("      (|a * w1 + b * w2| + |-b * w1 + a * w2|) / 2 := by")
w("    rw [← h1id]")
w("    exact abs_lin_lt hA hu hv")
w("  have hb2 : |w1 * (X - x2) + w2 * (Y - y2)| <")
w("      (|c * w1 + d * w2| + |-d * w1 + c * w2|) / 2 := by")
w("    rw [← h2id]")
w("    exact abs_lin_lt hC hu' hv'")
w("  have hL : |w1 * (x2 - x1) + w2 * (y2 - y1)| <")
w("      (|a * w1 + b * w2| + |-b * w1 + a * w2|) / 2 +")
w("        (|c * w1 + d * w2| + |-d * w1 + c * w2|) / 2 := by")
w("    have e : w1 * (x2 - x1) + w2 * (y2 - y1)")
w("        = (w1 * (X - x1) + w2 * (Y - y1)) - (w1 * (X - x2) + w2 * (Y - y2)) := by ring")
w("    rw [e]")
w("    have hsum : |(w1 * (X - x1) + w2 * (Y - y1)) - (w1 * (X - x2) + w2 * (Y - y2))| ≤")
w("        |w1 * (X - x1) + w2 * (Y - y1)| + |w1 * (X - x2) + w2 * (Y - y2)| := by")
w("      calc |(w1 * (X - x1) + w2 * (Y - y1)) - (w1 * (X - x2) + w2 * (Y - y2))|")
w("          = |(w1 * (X - x1) + w2 * (Y - y1)) + -(w1 * (X - x2) + w2 * (Y - y2))| := by")
w("            rw [sub_eq_add_neg]")
w("        _ ≤ |w1 * (X - x1) + w2 * (Y - y1)| + |-(w1 * (X - x2) + w2 * (Y - y2))| :=")
w("            abs_add_le _ _")
w("        _ = |w1 * (X - x1) + w2 * (Y - y1)| + |w1 * (X - x2) + w2 * (Y - y2)| := by")
w("            rw [abs_neg]")
w("    exact lt_of_le_of_lt hsum (add_lt_add hb1 hb2)")
w("  have hfin : |w1 * (x2 - x1) + w2 * (y2 - y1)| < w1 * (x2 - x1) + w2 * (y2 - y1) :=")
w("    lt_of_lt_of_le hL hkey")
w("  exact absurd hfin (not_lt.mpr (le_abs_self _))")
w("")

# per-pair lemmas
for pf in pairs:
    i = int(pf["i"]); j = int(pf["j"])
    w1 = F(pf["w1"]); w2 = F(pf["w2"])
    assert w1 ** 2 + w2 ** 2 == 1, (i, j)
    rho_i = F(pf["rho_i"]); rho_j = F(pf["rho_j"]); gap = F(pf["gap"])
    # verify key numerically in exact arithmetic
    key_lhs = rho_i + rho_j
    key_rhs = w1 * (xs[j] - xs[i]) + w2 * (ys[j] - ys[i])
    assert key_lhs <= key_rhs, (i, j, key_lhs, key_rhs)
    assert gap == key_rhs - key_lhs, (i, j)
    w("lemma pair_%d_%d {X Y : ℝ}" % (i, j))
    w("    (h1 : inside %s %s %s %s X Y)" % (lean_rat_p(xs[i]), lean_rat_p(ys[i]), lean_rat_p(as_[i]), lean_rat_p(bs[i])))
    w("    (h2 : inside %s %s %s %s X Y) : False :=" % (lean_rat_p(xs[j]), lean_rat_p(ys[j]), lean_rat_p(as_[j]), lean_rat_p(bs[j])))
    w("  sep (a := %s) (b := %s) (c := %s) (d := %s) (w1 := %s) (w2 := %s)" %
      (lean_rat_p(as_[i]), lean_rat_p(bs[i]), lean_rat_p(as_[j]), lean_rat_p(bs[j]),
       lean_rat_p(w1), lean_rat_p(w2)))
    w("    (x1 := %s) (y1 := %s) (x2 := %s) (y2 := %s) h1.1 h1.2 h2.1 h2.2" %
      (lean_rat_p(xs[i]), lean_rat_p(ys[i]), lean_rat_p(xs[j]), lean_rat_p(ys[j])))
    w("    (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
    w("")

# named witness vectors
w("/-- Centres, rotations of the 17 squares (denominator 10^12). -/")
w("noncomputable def sX : Fin 17 → ℝ := ![%s]" % (", ".join(lean_rat_p(q) for q in xs)))
w("noncomputable def sY : Fin 17 → ℝ := ![%s]" % (", ".join(lean_rat_p(q) for q in ys)))
w("noncomputable def sA : Fin 17 → ℝ := ![%s]" % (", ".join(lean_rat_p(q) for q in as_)))
w("noncomputable def sB : Fin 17 → ℝ := ![%s]" % (", ".join(lean_rat_p(q) for q in bs)))
w("")
w("/-- An explicit rational configuration of 17 rotated unit squares in a square of side 46756/10000.")
w("It is the Bidwell 1998 record packing (side 4.6755300936...) scaled by a factor 1 + 1/10^6,")
w("with every rotation angle replaced by an exact rational Pythagorean direction. -/")
w("theorem fits_46756 : Fits (46756 / 10000) := by")
w("  refine ⟨by norm_num, sX, sY, sA, sB, ?_, ?_⟩")
w("  · intro i")
w("    fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [sX, sY, sA, sB]")
w("  · intro i j hij X Y hi hj")
w("    fin_cases i")
for i in range(17):
    w("    · fin_cases j")
    for j in range(17):
        if j == i:
            w("      · exact absurd rfl hij")
        else:
            w("      · have h1 : inside %s %s %s %s X Y := by" % (
                lean_rat_p(xs[i]), lean_rat_p(ys[i]), lean_rat_p(as_[i]), lean_rat_p(bs[i])))
            w("          simpa [sX, sY, sA, sB] using hi")
            w("        have h2 : inside %s %s %s %s X Y := by" % (
                lean_rat_p(xs[j]), lean_rat_p(ys[j]), lean_rat_p(as_[j]), lean_rat_p(bs[j])))
            w("          simpa [sX, sY, sA, sB] using hj")
            (w("        exact pair_%d_%d h1 h2" % (i, j)) if i < j else w("        exact pair_%d_%d h2 h1" % (j, i)))
w("")
w("end Sq17Witness46756")
w("")

open(OUT, "w", encoding="utf-8").write("\n".join(L))
print("wrote", OUT, "lines", len(L))



