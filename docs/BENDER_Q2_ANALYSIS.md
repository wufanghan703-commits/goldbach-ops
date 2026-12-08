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
