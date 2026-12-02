import Mathlib

/-!
# Counting one residue class in an interval

For `0 < L`, the number of integers `t ∈ [a, b)` with `t ≡ r [MOD L]` is at most
`(b - a) / L + 1`.  Upper half of the class-count estimate used to decompose the
displacement of the b13 count `C n g h` under `n ↦ n + 2 j`.
-/

namespace B13CrtCount3

theorem card_filter_modEq_le {L a b r : ℕ} (hL : 0 < L) :
    ((Finset.Ico a b).filter (fun t => t ≡ r [MOD L])).card ≤ (b - a) / L + 1 := by
  classical
  set S := (Finset.Ico a b).filter (fun t => t ≡ r [MOD L]) with hS
  rcases Nat.lt_or_ge a b with hab | hba
  · have hcard : S.card ≤ (Finset.range ((b - a) / L + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun t : ℕ => (t - a) / L) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_Ico] at ht
        obtain ⟨⟨ha, hb⟩, _⟩ := ht
        have h1 : t - a ≤ b - a - 1 := by omega
        have h2 : (t - a) / L ≤ (b - a - 1) / L := Nat.div_le_div_right h1
        have h3 : (b - a - 1) / L ≤ (b - a) / L := Nat.div_le_div_right (by omega)
        simpa [Finset.mem_range] using Nat.lt_succ_of_le (le_trans h2 h3)
      · intro t1 ht1 t2 ht2 hq
        simp only [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_Ico] at ht1 ht2
        obtain ⟨⟨ha1, hb1⟩, hm1⟩ := ht1
        obtain ⟨⟨ha2, hb2⟩, hm2⟩ := ht2
        have hmod : t1 ≡ t2 [MOD L] := hm1.trans hm2.symm
        have hsub : t1 - a ≡ t2 - a [MOD L] :=
          Nat.ModEq.sub_right' (Iff.intro (fun _ => ha2) (fun _ => ha1)) hmod
        have hrem : (t1 - a) % L = (t2 - a) % L := hsub
        have e1 : t1 - a = L * ((t1 - a) / L) + (t1 - a) % L := (Nat.div_add_mod (t1 - a) L).symm
        have e2 : t2 - a = L * ((t2 - a) / L) + (t2 - a) % L := (Nat.div_add_mod (t2 - a) L).symm
        have hq' : (t1 - a) / L = (t2 - a) / L := hq
        have hfin : t1 - a = t2 - a := by rw [e1, e2, hq', hrem]
        omega
    simpa [Finset.card_range] using hcard
  · have hemp : S = ∅ := by
      ext t
      constructor
      · intro ht
        simp only [hS, Finset.mem_filter, Finset.mem_Ico] at ht
        omega
      · intro ht
        simp at ht
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

end B13CrtCount3
