# Bender n=3, q ≡ 2 (mod 3): why the elementary pigeonhole fails

## Setup
For `g = X^3 + (a-1)X^2 + BX + Cc`, `h = X^2 + (b-B)X + (c-Cc)`:
- `g` root-free, `h` irreducible ⇔ `(b-B)^2 - 4(c-Cc)` a non-square.
The q ≡ 1 (mod 3) slice used the non-cube pigeonhole (`2(q-1)/3 + (q-1)/2 > q`). For `q ≡ 2 (mod 3)` the cube map is bijective, that pigeonhole degenerates.

## Numeric count of good pairs (a,b,c) = (1,2,3)
| q | q mod 3 | #good (B,Cc) | density ≈ |
|---|---|---|---|
| 11 | 2 | 17 | 1 | | 13 | 1 | 23 | 1 | | 17 | 2 | 51 | 3 | | 19 | 1 | 56 | 2 | | 23 | 2 | 80 | 3 | | 29 | 2 | 136 | 4 | | 31 | 1 | 140 | 4 | | 37 | 1 | 233 | 6 | | 41 | 2 | 275 | 6 | | 43 | 1 | 315 | 7 | | 47 | 2 | 376 | 8 | | 53 | 2 | 450 | 8 |

Density is ≈ 1/6 of q², consistent with a main-term count q²/6 and error O(q^{3/2}) (cubic character sums), i.e. positivity for q large only via Weil-type bounds; simple union bounds give q²/3 - q²/2 < 0.

## Consequence
The q ≡ 2 slice of n=3 is research-level (cubic character sums / Bender's sieve), not an elementary pigeonhole; the n=3 slice for q≡1 is already kernel-verified (`artifacts/bender/BenderN3Q1.lean`, commit 60f5515).

## Paper assessment (arXiv:0809.4381v2, Bender)

Theorem 1.1: for monic `F` of degree `n ≥ 2` over `F_q`, odd `q > 3^{n^4} 16^{n^4} (n+1)^{8n^4+1}`,
`F = F_1 + F_2` with `deg F_1 = n-1`, `deg F_2 = n`, both monic irreducible.

The proof is *not* a counting-only argument:
- §2 builds Zariski-open sets `A_1..A_4 ⊂ H` (smooth curves, separable Gauss maps, no special tangents,
  irreducibility over extension fields) with `|H \ A_j| ≤ const(n) q^{I-1}` via hypersurface zero bounds;
- §3 invokes function-field Galois theory, a Galois-closure proposition (Prop 3.2/3.3 from [2]),
  the Chebotarev density theorem (Thm 3.5 of [2]) and a sieve to produce `b_0` with both
  `f_1(t+b_0,t)`, `f_2(t+b_0,t)` irreducible.

Formalizing this needs plane-curve/AG infrastructure, function-field Galois theory and Chebotarev —
none of which is in Mathlib at usable scale. Estimated effort: years, not weeks.

Consequence: the `q ≡ 2 (mod 3)` slice of `n = 3` cannot be closed by the elementary route;
our verified material is the `n = 2` slice and the `n = 3`, `q ≡ 1 (mod 3)` slice.
