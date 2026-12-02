# b13: the `farCount` term is small in the nondegenerate range

Date: 2026-12-02.  Author: `wufanghan703-commits` (desk lease held).

## 1. The statement's `C` and the cutoff `edge`

The frozen statement defines

```
edge n = ⌊n^(63/64)⌋
C n g h = #{ t ∈ Icc 1 (n-1) : g ∣ t ∧ h ∣ (n-t) ∧ edge n < t ∧ edge n < n-t }
```

Lean verification: `B13EdgeCutoff.C_eq_zero_of_two_edge_ge`
(`artifacts/b13/B13EdgeCutoff.lean`, `lake env lean` exit 0) proves
`n ≤ 2 * edge n → C n g h = 0`.

Consequences:

* `2 * edge n < n` ⇔ `n > 2^64` (since `n^(63/64) < n/2` ⇔ `n^(1/64) > 2`).
  So for **all** `n ≤ 2^64`, `C ≡ 0` and `farCount n = -n * T(n)` where
  `T(n) = Σ w·mh/L` — the Θ(n) trivial regime.
* For `n > 2^64` the window `(edge, n-edge)` is nonempty and the count is
  `C = (n - 2·edge)/L + O(1/L)`, `L = lcm(g,h)`, while the main term is
  `M = d·n/(g h) = n/L`.  Hence

  ```
  C - M = -2·edge/L + O(1/L),        (★)
  ```

  and therefore

  ```
  |farCount n| ≤ (2·edge n + 1) · V(n),   V(n) = Σ |w·mh| / L.     (★★)
  ```

## 2. Crude bound for `V`

For a contributing pair `g = a·b`, `h = b'·c` (`b = b'` prime, `c ≤ U = n^(1/16)`):

* `|w| = |Σ_{U<d|a} μ_d| · |FPrime(PL,b)| ≤ C_μ · Λ(b)` (for prime `b > PL`,
  `FPrime` has the single term `Λ(b)`);
* `|mh| = |μ(c)|·Λ(b) ≤ Λ(b)`;
* `1/L = d/(g h)`, `d = gcd(g,h) = gcd(a b, b c)` divides `b·gcd(a,c)`, so
  `1/L ≤ gcd(a,c)/(a b c) ≤ (1/a)·(gcd(a,c)/c) ≤ 1/a` (since `gcd ≤ c`).

Summing over `a ≤ B₁ = n^(1/4)`, `b ≤ K = n^(33/64)`, `c ≤ U`:

```
V ≤ (Σ_{a≤B₁} 1/a)(Σ_{b≤K} Λ(b)²/b)(Σ_{c≤U} gcd-corr) ≤ log n · log³ n · polylog
```

using `Σ_{b≤K} Λ(b)²/b = O(log³ K)` and `Σ_{a,c} gcd(a,c)/(a c) = O(log² n)`.
So `V(n) = O(log^5 n)`, and (★★) gives

```
farCount n = O(n^(63/64) · log^5 n) = o(n)      (n > 2^64).
```

**This proves the `farCount` summand of the frozen residual is `o(n)`** once the
`C`-count identity (★) is formalized; the truncation at `n = 2^64` is harmless
because the statement only needs `n ≥ N`.

## 3. Numeric validation of (★)

`artifacts/b13/tools/b13_synthetic_edge_probe.py` shrinks `edge` artificially to
`n/8` so the interval is nonempty and checks `farCount ≈ -(2·edge+1)·T`:

| n | edge | far | pred | ratio |
|---|---|---|---|---|
| 10⁴ | 1,250 | 186.7 | 163.0 | 1.15 |
| 2·10⁴ | 2,500 | 631.4 | 454.1 | 1.39 |
| 5·10⁴ | 6,250 | 2,588 | 2,338 | 1.11 |
| 10⁵ | 12,500 | 1,985 | 2,360 | 0.84 |

The residual `|far - pred|/n ≤ 9·10⁻³` is consistent with (★) + the `O(1/L)`
correction; the ratio scatter is the size of `V`-type remainders.

## 4. What this does not do

`insideHigh`, `outsideLow`, `outsideHigh` carry terms of size
`M = n/L` (their window functions `integral`, `lowExteriorWindow` are
`symmetric + countMain - ∫_W`), i.e. exactly the `n·Σ w·mh/L` piece that
`farCount` cancels only down to `O(n^(63/64))`.  The residual is therefore
*not* term-by-term small; the remaining work is the cancellation of those
`n/L` terms across `outsideLow`/`outsideHigh`/`insideHigh`, which is the
B13 paper-level estimate.  This note only pins the `farCount` summand and
records the exact formulas.
