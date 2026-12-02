/-
B13 point-concentration: the elementary half of the reduction.

The frozen B13 point task is, with `g` the frozen residual,

  `∀ e > 0, ∃ N, ∀ n ≥ N, Even n → energy g n ≤ mean g n n.sqrt + e`

where `energy g n = (‖g n‖ / n)^2` and `mean` is the average of `energy` over
the window `[n, n + 2 * n.sqrt]`.  Two facts hold at the level of pure
algebra, for every residual and every window length:

* `saving g` (i.e. `‖g n‖ = o(n)`) implies the point inequality, because
  the mean is nonnegative;
* conversely, the point inequality together with the *window mean bound*
  `mean g n n.sqrt = O(1)` (the two accepted sibling tasks) implies
  `saving g`.

So the point task is equivalent to `saving (frozenResidual)`, i.e. to the
whole open B13 target once the two accepted mean statements are used.  This
file proves both implications in the abstract; the instantiation on the desk
definitions is `B13WindowDelivery.frozenResidual` for `g`, with the window
mean bound supplied by `B13ResidualShortWindowConcentration` and
`B13ResidualDyadicMeanSquare`.
-/
import Mathlib

namespace GoldbachB13Reduction

/-- Squared normalized size of the residual at `n`. -/
noncomputable def energyf (g : ℕ → ℂ) (n : ℕ) : ℝ := (‖g n‖ / (n : ℝ)) ^ 2

/-- The square-root-window mean of the normalized square. -/
noncomputable def meanf (g : ℕ → ℂ) (n H : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (H + 1), energyf g (n + 2 * j)) / ((H + 1 : ℕ) : ℝ)

/-- Point concentration: at every large even target the normalized square
exceeds its square-root-window mean by at most any prescribed tolerance. -/
def PointConc (g : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    energyf g n ≤ meanf g n n.sqrt + e

/-- Pointwise little-o of the residual along the even integers. -/
def Saving (g : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ‖g n‖ ≤ e * (n : ℝ)

/-- The window mean itself is eventually small (what the two accepted B13
sibling tasks provide for the frozen residual). -/
def WindowMeanSmall (g : ℕ → ℂ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    meanf g n n.sqrt ≤ e

lemma meanf_nonneg (g : ℕ → ℂ) (n H : ℕ) : 0 ≤ meanf g n H := by
  unfold meanf
  apply div_nonneg
  · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  · positivity

/-- `energy ≤ e^2` is exactly `‖g n‖ ≤ e * n` for `e ≥ 0`, `n ≥ 1`. -/
lemma energyf_le_iff {g : ℕ → ℂ} {n : ℕ} (hn : 1 ≤ n) {e : ℝ} (he : 0 ≤ e) :
    energyf g n ≤ e ^ 2 ↔ ‖g n‖ ≤ e * (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ ‖g n‖ / (n : ℝ) := div_nonneg (norm_nonneg _) hnpos.le
  constructor
  · intro h
    have hratio : ‖g n‖ / (n : ℝ) ≤ e := by
      have h2 : (‖g n‖ / (n : ℝ)) ^ 2 ≤ e ^ 2 := h
      have ha := (sq_le_sq.mp h2)
      rwa [abs_of_nonneg hnn, abs_of_nonneg he] at ha
    rw [div_le_iff₀ hnpos] at hratio
    linarith
  · intro h
    have hratio : ‖g n‖ / (n : ℝ) ≤ e := by
      rw [div_le_iff₀ hnpos]
      linarith
    unfold energyf
    calc (‖g n‖ / (n : ℝ)) ^ 2 = (‖g n‖ / (n : ℝ)) * (‖g n‖ / (n : ℝ)) := by ring
      _ ≤ e * e := mul_self_le_mul_self hnn hratio
      _ = e ^ 2 := by ring

/-- Saving implies point concentration. -/
theorem pointConc_of_saving {g : ℕ → ℂ} (hs : Saving g) : PointConc g := by
  intro e he
  rcases le_or_gt (1 : ℝ) e with h1 | h1
  · obtain ⟨N, hN⟩ := hs 1 one_pos
    refine ⟨max N 1, ?_⟩
    intro n hn hev
    have hN' : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have h := hN n hN' hev
    have hen : energyf g n ≤ 1 := by
      have := (energyf_le_iff (g := g) hn1 zero_le_one).mpr (by simpa using h)
      simpa using this
    have hm := meanf_nonneg g n n.sqrt
    linarith
  · have hepos : 0 < e := he
    have hsqrt : 0 < Real.sqrt e := Real.sqrt_pos.mpr hepos
    have hsq : (Real.sqrt e) ^ 2 = e := Real.sq_sqrt hepos.le
    obtain ⟨N, hN⟩ := hs (Real.sqrt e) hsqrt
    refine ⟨max N 1, ?_⟩
    intro n hn hev
    have hN' : N ≤ n := le_trans (le_max_left N 1) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have h := hN n hN' hev
    have hen : energyf g n ≤ e := by
      have := (energyf_le_iff (g := g) hn1 (le_of_lt hsqrt)).mpr h
      rw [← hsq]
      exact this
    have hm := meanf_nonneg g n n.sqrt
    linarith

/-- Point concentration plus the accepted window mean bound imply saving:
this is the direction that turns the last open conjunct into `o(n)`. -/
theorem saving_of_pointConc {g : ℕ → ℂ} (hp : PointConc g) (hm : WindowMeanSmall g) :
    Saving g := by
  intro d hd
  have hd2 : 0 < d ^ 2 / 2 := by positivity
  obtain ⟨N1, hN1⟩ := hm (d ^ 2 / 2) hd2
  obtain ⟨N2, hN2⟩ := hp (d ^ 2 / 2) hd2
  refine ⟨max N1 (max N2 1), ?_⟩
  intro n hn hev
  have h1 : N1 ≤ n := le_trans (le_max_left N1 (max N2 1)) hn
  have h2 : N2 ≤ n := le_trans (le_max_left N2 1) (le_trans (le_max_right N1 (max N2 1)) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right N2 1) (le_trans (le_max_right N1 (max N2 1)) hn)
  have hm' := hN1 n h1 hev
  have hp' := hN2 n h2 hev
  have hen : energyf g n ≤ d ^ 2 := by linarith
  exact (energyf_le_iff (g := g) (e := d) hn1 (le_of_lt hd)).mp hen

/-- Under the accepted window mean bound, the open point task is equivalent
to the pointwise saving statement. -/
theorem pointConc_iff_saving {g : ℕ → ℂ} (hm : WindowMeanSmall g) :
    PointConc g ↔ Saving g :=
  ⟨fun hp => saving_of_pointConc hp hm, pointConc_of_saving⟩

end GoldbachB13Reduction
