# Bender n=3 reduction (verified)

`artifacts/bender/BenderN3Reduction.lean` compiles with Lean 4.36.0 + Mathlib fc4f59e5
(`lake env lean`, exit 0).

Parametrisation (derived, corrects the earlier D = a - A mistake):
for f = X^3 + aX^2 + bX + c the decomposition f = g + h with g monic cubic, h monic quadratic is

  g = X^3 + (a-1)X^2 + B X + Cc        (so X^2 coefficient is forced: A = a-1)
  h = X^2 + (b - B)X + (c - Cc)

free parameters B, Cc, with:
* g irreducible  <=> g has no root (degree 3),
* h irreducible  <=> (b-B)^2 - 4(c-Cc) is a non-square (char != 2).

Verified lemmas: decompose_add, decompose_monic, decompose_natDegree, cubic_monic,
cubic_natDegree, cubic_irreducible_of_no_root, quadratic_irreducible_of_discrim_nonsquare,
bender_three_of_exists.

What remains (research): prove that for every a b c (q odd) some (B, Cc) exists; the naive
union bounds do not close, it is a finite-field counting problem (character sums / Weil bound).