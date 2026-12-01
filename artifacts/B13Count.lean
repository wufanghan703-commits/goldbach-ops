import Mathlib

/-!
# B13-S3a 计数核心：可除点集的间隔引理

`farCount` 中的 `C n g h` 数 `t ∈ [1, n-1]` 满足 `g ∣ t`、`h ∣ n - t`（并加 `edge` 截断）。
本文件证明其**上界**：这样的 `t` 两两间隔至少 `lcm g h`，因此
`C n g h ≤ n / lcm g h + 1`，即主项 `gcd(g,h)·n/(g·h) = n / lcm g h` 加一个绝对常数。
-/

namespace B13Count

/-- 若 `t₁ < t₂` 都满足 `g ∣ t`、`h ∣ n - t` 且 `t₂ ≤ n`，则 `lcm g h ∣ t₂ - t₁`。 -/
theorem lcm_dvd_sub {n g h t₁ t₂ : ℕ} (h₁g : g ∣ t₁) (h₂g : g ∣ t₂)
    (h₁h : h ∣ n - t₁) (h₂h : h ∣ n - t₂) (ht : t₁ < t₂) (h₂n : t₂ ≤ n) :
    Nat.lcm g h ∣ t₂ - t₁ := by
  have hg : g ∣ t₂ - t₁ := Nat.dvd_sub h₂g h₁g
  have hh : h ∣ t₂ - t₁ := by
    have hsub : n - t₁ - (n - t₂) = t₂ - t₁ := by omega
    rw [← hsub]
    exact Nat.dvd_sub h₁h h₂h
  exact Nat.lcm_dvd hg hh

/-- 可除点集：`t ∈ [1, n-1]`、`g ∣ t`、`h ∣ n - t`（不含 edge 截断的版本）。 -/
def divSet (n g h : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun t => g ∣ t ∧ h ∣ n - t

theorem mem_divSet {n g h t : ℕ} :
    t ∈ divSet n g h ↔ 1 ≤ t ∧ t ≤ n - 1 ∧ g ∣ t ∧ h ∣ n - t := by
  unfold divSet
  simp [and_assoc]

/-- **间隔引理**：`divSet n g h` 的元素两两间隔至少 `lcm g h`。 -/
theorem gap_divSet {n g h : ℕ} (_hg : 0 < g) (_hh : 0 < h) :
    ∀ a ∈ divSet n g h, ∀ b ∈ divSet n g h, a < b → a + Nat.lcm g h ≤ b := by
  intro a ha b hb hab
  rw [mem_divSet] at ha hb
  obtain ⟨_, ha_n, hag, hah⟩ := ha
  obtain ⟨_, hb_n, hbg, hbh⟩ := hb
  have hbn : b ≤ n := by omega
  have hdvd := lcm_dvd_sub hag hbg hah hbh hab hbn
  have hdiff : 0 < b - a := Nat.sub_pos_of_lt hab
  have hLle : Nat.lcm g h ≤ b - a := Nat.le_of_dvd hdiff hdvd
  have hsum : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt hab)
  omega

/-- 元素个数上界：`C n g h ≤ n / lcm g h + 1`。 -/
theorem card_divSet_le (n g h : ℕ) (hg : 0 < g) (hh : 0 < h) :
    (divSet n g h).card ≤ n / Nat.lcm g h + 1 := by
  set L := Nat.lcm g h with hLdef
  have hL : 0 < L := Nat.lcm_pos hg hh
  have hgap := gap_divSet (n := n) (g := g) (h := h) hg hh
  have hinj : ∀ a ∈ divSet n g h, ∀ b ∈ divSet n g h, a / L = b / L → a = b := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · have hle := hgap a ha b hb h
      have h1 : (a + L) / L = a / L + 1 := by
        rw [Nat.add_div_of_dvd_left (dvd_refl L), Nat.div_self hL]
      have h2 : (a + L) / L ≤ b / L := Nat.div_le_div_right hle
      omega
    · exact h
    · have hle := hgap b hb a ha h
      have h1 : (b + L) / L = b / L + 1 := by
        rw [Nat.add_div_of_dvd_left (dvd_refl L), Nat.div_self hL]
      have h2 : (b + L) / L ≤ a / L := Nat.div_le_div_right hle
      omega
  have hcard : (divSet n g h).card = ((divSet n g h).image (fun t => t / L)).card := by
    rw [Finset.card_image_of_injOn hinj]
  have hsub : (divSet n g h).image (fun t => t / L) ⊆ Finset.range (n / L + 1) := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [mem_divSet] at ht
    rw [Finset.mem_range]
    have htn : t ≤ n := by omega
    have hle : t / L ≤ n / L := Nat.div_le_div_right htn
    omega
  calc (divSet n g h).card = ((divSet n g h).image (fun t => t / L)).card := hcard
    _ ≤ (Finset.range (n / L + 1)).card := Finset.card_le_card hsub
    _ = n / L + 1 := Finset.card_range _

end B13Count
