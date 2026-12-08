import Mathlib

namespace BenderCnt

variable {q : ℕ} [Fact q.Prime]

theorem units_card : Nat.card (ZMod q)ˣ = q - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]

theorem cube_range_card (h3 : 3 ∣ q - 1) :
    Nat.card (MonoidHom.range (powMonoidHom 3 : (ZMod q)ˣ →* (ZMod q)ˣ)) = (q - 1) / 3 := by
  rw [IsCyclic.card_powMonoidHom_range, units_card, Nat.gcd_eq_right h3]

theorem sq_range_card (hq2 : q ≠ 2) :
    Nat.card (MonoidHom.range (powMonoidHom 2 : (ZMod q)ˣ →* (ZMod q)ˣ)) = (q - 1) / 2 := by
  have hodd : Odd q := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact Nat.odd_iff.mpr h
  obtain ⟨k, hk⟩ := hodd
  have h2 : 2 ∣ q - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  rw [IsCyclic.card_powMonoidHom_range, units_card, Nat.gcd_eq_right h2]

theorem card_powImage (d : ℕ) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ d = u)).card
      = Nat.card (MonoidHom.range (powMonoidHom d : (ZMod q)ˣ →* (ZMod q)ˣ)) := by
  rw [← Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr
    (Equiv.subtypeEquivRight (by intro u; simp [MonoidHom.mem_range, powMonoidHom_apply]))

theorem card_cubeImage (h3 : 3 ∣ q - 1) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 3 = u)).card
      = (q - 1) / 3 := by
  rw [card_powImage 3, cube_range_card h3]

theorem card_sqImage (hq2 : q ≠ 2) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 2 = u)).card
      = (q - 1) / 2 := by
  rw [card_powImage 2, sq_range_card hq2]

theorem card_nonCube (h3 : 3 ∣ q - 1) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u)).card
      = 2 * ((q - 1) / 3) := by
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact units_card
  have hsplit : (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u))
      = Finset.univ \ (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 3 = u)) := by
    ext u; simp
  rw [hsplit, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
    card_cubeImage h3]
  obtain ⟨k, hk⟩ := h3
  omega

theorem card_nonSquare (hq2 : q ≠ 2) :
    (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u)).card
      = (q - 1) / 2 := by
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card]; exact units_card
  have hsplit : (Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u))
      = Finset.univ \ (Finset.univ.filter (fun u : (ZMod q)ˣ => ∃ v : (ZMod q)ˣ, v ^ 2 = u)) := by
    ext u; simp
  rw [hsplit, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
    card_sqImage hq2]
  have hodd : Odd q := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact Nat.odd_iff.mpr h
  obtain ⟨k, hk⟩ := hodd
  omega

theorem exists_beta (hq : 11 ≤ q) (h3 : 3 ∣ q - 1) (K : ZMod q) :
    ∃ β : ZMod q, (¬ ∃ v : ZMod q, v ^ 3 = -β) ∧ (¬ ∃ w : ZMod q, w ^ 2 = K + 4 * β) := by
  have hp : q.Prime := Fact.out
  have hq2 : q ≠ 2 := by omega
  have hodd : Odd q := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq2' : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h
    have := Nat.le_of_dvd (by norm_num) hq2'
    omega
  have h4ne : (4 : ZMod q) ≠ 0 := by
    have h4 : (4 : ZMod q) = (2 : ZMod q) * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero h2ne h2ne
  set A : Finset (ZMod q) :=
    Finset.univ.filter (fun b : ZMod q => ¬ ∃ v : ZMod q, v ^ 3 = -b)
  set B : Finset (ZMod q) :=
    Finset.univ.filter (fun b : ZMod q => ¬ ∃ w : ZMod q, w ^ 2 = K + 4 * b)
  set NC : Finset (ZMod q)ˣ :=
    Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u)
  set NS : Finset (ZMod q)ˣ :=
    Finset.univ.filter (fun u : (ZMod q)ˣ => ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u)
  have hinjA : Function.Injective (fun u : (ZMod q)ˣ => (-(u : ZMod q))) := by
    intro a b hab
    have h : (a : ZMod q) = (b : ZMod q) := by
      have := congrArg Neg.neg hab
      simpa using this
    exact Units.ext h
  have hinjB : Function.Injective
      (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹) := by
    intro a b hab
    have h1 : ((a : ZMod q) - K) = ((b : ZMod q) - K) :=
      mul_right_cancel₀ (inv_ne_zero h4ne) hab
    have h2 : (a : ZMod q) = (b : ZMod q) := by
      have := congrArg (fun x => x + K) h1
      simpa [sub_add_cancel] using this
    exact Units.ext h2
  have hAsub : NC.image (fun u : (ZMod q)ˣ => (-(u : ZMod q))) ⊆ A := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    have hu' : ¬ ∃ v : (ZMod q)ˣ, v ^ 3 = u := (Finset.mem_filter.mp hu).2
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨v, hv⟩
    rw [neg_neg] at hv
    apply hu'
    have hv0 : v ≠ 0 := by
      intro h0
      rw [h0] at hv
      simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0)] at hv
      exact Units.ne_zero u hv.symm
    refine ⟨(isUnit_iff_ne_zero.mpr hv0).unit, ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    exact hv
  have hBsub : NS.image (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹) ⊆ B := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    have hu' : ¬ ∃ v : (ZMod q)ˣ, v ^ 2 = u := (Finset.mem_filter.mp hu).2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨w, hw⟩
    apply hu'
    have hβ : (K : ZMod q) + 4 * (((u : ZMod q) - K) * (4 : ZMod q)⁻¹) = (u : ZMod q) := by
      field_simp
      ring
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0] at hw
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)] at hw
      have hu0 : (u : ZMod q) = 0 := by rw [← hβ, hw]
      exact Units.ne_zero u hu0
    refine ⟨(isUnit_iff_ne_zero.mpr hw0).unit, ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hw, hβ]
  have hAlow : 2 * ((q - 1) / 3) ≤ A.card := by
    have hc : (NC.image (fun u : (ZMod q)ˣ => (-(u : ZMod q)))).card = NC.card :=
      Finset.card_image_of_injective _ hinjA
    calc 2 * ((q - 1) / 3) = NC.card := (card_nonCube h3).symm
      _ = (NC.image (fun u : (ZMod q)ˣ => (-(u : ZMod q)))).card := hc.symm
      _ ≤ A.card := Finset.card_le_card hAsub
  have hBlow : (q - 1) / 2 ≤ B.card := by
    have hc : (NS.image (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹)).card = NS.card :=
      Finset.card_image_of_injective _ hinjB
    calc (q - 1) / 2 = NS.card := (card_nonSquare hq2).symm
      _ = (NS.image (fun u : (ZMod q)ˣ => ((u : ZMod q) - K) * (4 : ZMod q)⁻¹)).card := hc.symm
      _ ≤ B.card := Finset.card_le_card hBsub
  by_contra hcon
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hbA hbB
    have hbA' : ¬ ∃ v : ZMod q, v ^ 3 = -b := (Finset.mem_filter.mp hbA).2
    have hbB' : ¬ ∃ w : ZMod q, w ^ 2 = K + 4 * b := (Finset.mem_filter.mp hbB).2
    exact hcon ⟨b, hbA', hbB'⟩
  have hcard := Finset.card_union_add_card_inter A B
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, add_zero] at hcard
  have hle : A.card + B.card ≤ q := by
    have := Finset.card_le_univ (A ∪ B)
    rw [hcard] at this
    simpa [ZMod.card] using this
  have hsum : q < 2 * ((q - 1) / 3) + (q - 1) / 2 := by
    obtain ⟨a, ha⟩ := h3
    obtain ⟨b, hb⟩ := hodd
    omega
  omega
end BenderCnt
