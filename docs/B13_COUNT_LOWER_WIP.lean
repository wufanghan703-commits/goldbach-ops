import Mathlib
import Conjectures.Goldbach.B13Count

/-!
# B13 计数下界的 CRT 核心

同余方程 `t ≡ 0 (mod g)`、`t ≡ n (mod h)` 在 `[1, n-1]` 内非空（当 `gcd(g,h) ∣ n`
且 `lcm(g,h) ≤ n-1`）。这给出 `B13Count.divSet` 的非空性，也是 `C ≥ n/lcm - O(1)`
下界计数的起点。
-/

namespace B13CountLower

open Finset

/-- CRT：存在 `k < lcm(g,h)` 使 `k ≡ 0 (mod g)`、`k ≡ n (mod h)`，前提 `gcd(g,h) ∣ n`。 -/
theorem exists_solution {n g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hdiv : Nat.gcd g h ∣ n) :
    ∃ k : ℕ, k < Nat.lcm g h ∧ k ≡ 0 [MOD g] ∧ k ≡ n [MOD h] := by
  have hprov : (0 : ℕ) ≡ n [MOD Nat.gcd g h] := (Nat.modEq_zero_iff_dvd.mpr hdiv).symm
  have hcr := Nat.chineseRemainder' (n := g) (m := h) (a := 0) (b := n) hprov
  refine ⟨hcr.val, ?_, hcr.property.1, hcr.property.2⟩
  exact Nat.chineseRemainder'_lt_lcm hprov (Nat.pos_iff_ne_zero.mp hg) (Nat.pos_iff_ne_zero.mp hh)

/-- 若 `t` 在 `[1, n-1]` 中且满足两条同余，则 `t` 属于 `B13Count.divSet n g h`。 -/
theorem mem_divSet_of_modEq {n g h t : ℕ} (hg : 0 < g) (hh : 0 < h)
    (ht1 : 1 ≤ t) (htn : t ≤ n - 1) (hg' : t ≡ 0 [MOD g]) (hh' : t ≡ n [MOD h]) :
    t ∈ B13Count.divSet n g h := by
  rw [B13Count.mem_divSet]
  refine ⟨ht1, htn, Nat.modEq_zero_iff_dvd.mp hg', ?_⟩
  have hle : t ≤ n := le_trans htn (Nat.sub_le n 1)
  have hd : (h : ℤ) ∣ ((n : ℤ) - (t : ℤ)) := (Nat.modEq_iff_dvd).mp hh'
  have hcast : ((n - t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := by
    have : (t : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
    omega
  rw [← hcast] at hd
  exact Int.natCast_dvd_natCast.mp hd

/-- 同余解在 `[1, n-1]` 内存在：`gcd ∣ n` 且 `lcm ≤ n-1`。 -/
theorem exists_mem_divSet {n g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (hdiv : Nat.gcd g h ∣ n) (hL : Nat.lcm g h ≤ n - 1) :
    (B13Count.divSet n g h).Nonempty := by
  obtain ⟨k, hklt, hkg, hkh⟩ := exists_solution hg hh hdiv
  have hLpos : 0 < Nat.lcm g h := Nat.lcm_pos hg hh
  have hLle : Nat.lcm g h ≤ n := le_trans hL (Nat.sub_le n 1)
  have hdg : g ∣ Nat.lcm g h := Nat.dvd_lcm_left g h
  have hdh : h ∣ Nat.lcm g h := Nat.dvd_lcm_right g h
  by_cases hk0 : k = 0
  · refine ⟨Nat.lcm g h, ?_⟩
    have hn0 : n ≡ 0 [MOD h] := hkh.symm.trans (by rw [hk0])
    have hhd : h ∣ n := Nat.modEq_zero_iff_dvd.mp hn0
    have hhL : h ∣ n - Nat.lcm g h := Nat.dvd_sub hhd hdh
    refine mem_divSet_of_modEq hg hh (by omega) hL ?_ ?_
    · rw [Nat.modEq_zero_iff_dvd]
      exact hdg
    · have hcast : ((n - Nat.lcm g h : ℕ) : ℤ) = (n : ℤ) - (Nat.lcm g h : ℤ) := by
        have : (Nat.lcm g h : ℤ) ≤ (n : ℤ) := by exact_mod_cast hLle
        omega
      rw [Nat.modEq_iff_dvd, ← hcast]
      exact Int.natCast_dvd_natCast.mpr hhL
  · refine ⟨k, ?_⟩
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hkL : k ≤ n - 1 := le_trans (le_of_lt hklt) hL
    exact mem_divSet_of_modEq hg hh hk1 hkL hkg hkh

end B13CountLower
