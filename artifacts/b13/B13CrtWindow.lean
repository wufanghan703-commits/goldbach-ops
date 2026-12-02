import Conjectures.Goldbach.B13CrtCount2
import Conjectures.Goldbach.B13CrtCount3

/-!
# b13: window-growth bound for one residue class

`C n g h` counts the elements of a modulus-`L` residue class inside the window
`[edge+1, n-edge]`.  This file bounds the growth of such a count when the window
is extended by `2*j` at the right end: at most `(2*j)/L + 1` new elements.

This is the elementary half of the displacement reduction: for a fixed pair
`(g,h)` the counts for `n` and `n+2j` differ by `O(j/L + 1)` in the same class.
-/

open Finset

namespace B13CrtWindow

/-- Extending the window `[a,b)` to `[a,b+2j)` adds at most `(2*j)/L + 1`
elements of a fixed residue class modulo `L`. -/
theorem card_window_add_le {L a b j r : ℕ} (hL : 0 < L) (hab : a ≤ b) :
    ((Finset.Ico a (b + 2 * j)).filter (fun t => t ≡ r [MOD L])).card
      ≤ ((Finset.Ico a b).filter (fun t => t ≡ r [MOD L])).card + (2 * j) / L + 1 := by
  have hsplit : Finset.Ico a b ∪ Finset.Ico b (b + 2 * j) = Finset.Ico a (b + 2 * j) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  rw [← hsplit, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Ico a b).filter (fun t => t ≡ r [MOD L]))
      ((Finset.Ico b (b + 2 * j)).filter (fun t => t ≡ r [MOD L])) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx hx'
    omega
  rw [Finset.card_union_of_disjoint hdisj]
  have hnew := B13CrtCount3.card_filter_modEq_le (L := L) (a := b) (b := b + 2 * j) (r := r) hL
  have : ((Finset.Ico b (b + 2 * j)).filter (fun t => t ≡ r [MOD L])).card
      ≤ (2 * j) / L + 1 := by
    simpa [Nat.add_sub_cancel] using hnew
  omega

end B13CrtWindow
