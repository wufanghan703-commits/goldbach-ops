# b13: the `farCount` term — corrected analysis

Date: 2026-12-02. Author: `wufanghan703-commits` (desk lease held).

> **Correction (22:35).** An earlier version of this note claimed
> `farCount = O(n^(63/64)·log^5 n)`.  That was **wrong**: it silently treated the
> fractional-part error of the floor sum as `O(1/L)`, but it is `O(1)` per pair.
> The corrected statement is below.  No proof of `farCount = o(n)` is claimed.

## 1. Exact count

```
edge n = ⌊n^(63/64)⌋
C n g h = #{ t ∈ Icc 1 (n-1) : g ∣ t ∧ h ∣ (n-t) ∧ edge n < t ∧ edge n < n-t }
```

`B13EdgeCutoff.C_eq_zero_of_two_edge_ge` (kernel-verified) gives
`n ≤ 2·edge n → C n g h = 0`.  Since `2·edge n < n ⇔ n > 2^64`, the whole
computable range is the trivial regime `C ≡ 0`.

For `n > 2^64` write `d = gcd(g,h)`, `L = lcm(g,h)`, and let `t₀ ∈ [0,L)` be the
CRT solution of `t ≡ 0 (mod g)`, `t ≡ n (mod h)` (it exists iff `d ∣ n`).
Then, with `A = (n - edge - 1 - t₀)/L` and `B = (edge - t₀)/L`,

```
C = ⌊A⌋ - ⌊B⌋ = (n - 2·edge - 1)/L - (frac A - frac B),     |frac A - frac B| < 1.
```

Since the main term is `M = d·n/(g h) = n/L`,

```
farCount n = -Σ w·mh·(2·edge+1)/L  +  R n ,
R n        =  Σ w·mh·(frac B - frac A),        |R n| ≤ Σ |w·mh|.
```

So `farCount = -(2·edge+1)·T(n) + R(n)` with `T = Σ w·mh/L` and `R` a weighted
sum of **fractional parts** — not a small quantity a priori (only
`|R| ≤ Σ|w·mh|`, and `R` needs cancellation between pairs).

## 2. What is true

* `T(n)` is a fixed arithmetic sum; numerically `T ∈ [-0.19, -0.065]` for
  `n = 10^4 … 2·10^5` (`artifacts/b13/tools/b13_coef_probe.py`), so the first
  term is `O(n^(63/64)) = o(n)` **if** `T` stays bounded.
* Numerically `|R|/n ≤ 9·10^-3` at the tested `n` (synthetic-edge probe), i.e.
  `R` is much smaller than the trivial bound `Σ|w·mh|`; but this is empirical.
* Consequence: proving `farCount = o(n)` needs either a bound on the
  fractional-part sum `R`, or a different decomposition.  This is genuine
  arithmetic content, not a counting technicality.

## 3. Numeric validation of the identity

`tools/b13_synthetic_edge_probe.py` (artificially `edge = n/8`, so the interval
is nonempty) checks `farCount ≈ -(2·edge+1)·T`:

| n | edge | far | pred | ratio |
|---|---|---|---|---|
| 10⁴ | 1,250 | 186.7 | 163.0 | 1.15 |
| 2·10⁴ | 2,500 | 631.4 | 454.1 | 1.39 |
| 5·10⁴ | 6,250 | 2,588 | 2,338 | 1.11 |
| 10⁵ | 12,500 | 1,985 | 2,360 | 0.84 |

Deviation `|far - pred|/n ≤ 9·10^-3` is the `R` term.

## 4. Bearing on the residual

`insideHigh`, `outsideLow`, `outsideHigh` carry terms of size `M = n/L`
(`integral`, `lowExteriorWindow` are `symmetric + countMain - ∫_W`), i.e. the
same `n·Σ w·mh/L` structure.  `farCount` cancels the `n/L` part down to
`−(2edge+1)/L`, i.e. a factor `n^{-1/64}` smaller, but the fractional-part
remainder `R` remains.  The residual's `o(n)` is therefore *not* term-by-term;
it requires the cross-cancellation of the `n/L` pieces and control of the
fractional-part sums — the B13 paper-level estimate.
