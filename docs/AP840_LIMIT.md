# AP-840 gap: the segment (1e10, 1e12) is unreachable with the shipped inputs

**Claim.** Every accepted prime-counting-in-AP task with the explicit constant 840 covers either
the window `[8e9, 1e10]` (proof by kernel certificate) or the tail `(1e12, inf)` (proof from GRH).
No accepted module covers `(1e10, 1e12]`. Every cut child that asks for x in that segment -
e.g. `L-goldbach-cut-1bf54398bd03ed7c0822bb8a` (q in {14,16}, `[8e9, 1e12)`) - therefore asks
for a statement that cannot be assembled from the modules the desk currently ships.

## 1. What is published

| module | coverage | size |
| --- | --- | --- |
| `Task014f4e0f3b36a00d70b79270` | q <= 8, `[8e9, 9e9]`, two-sided | 2,043,433 B |
| `Task51ebe2106a7ce7d12ca5fbcf` | even 4 < q <= 10, `[8e9, 1e10]`, two-sided | 1,681,267 B |
| `Task56fd6579fea9dc11e8ad1611` | q <= 10, `[8e9, 9e9]`, two-sided | 2,002,910 B |
| `Taskc984750b9ad88b3a887fe5b2` | q <= 10, `[8e9, 1e10]`, two-sided | 1,225,757 B |
| `Taskda667fd7…`, `Taske4ac785c…`, `Task8e37576b…` | q <= 30, `x > 1e12` | small |
| `Task0d2e6d8f…`, `Taskcf7138e7…`, `Taskfe7fb958…` | q <= 10, `x > 1e12` | small |

So `(1e10, 1e12]` is empty for every q, not just q in {14,16}.

## 2. The GRH route cannot reach it

`Conjectures.Goldbach.GmUnsmoothPsiAp` (GRH as a hypothesis, `x >= 100`) gives

    |psi(x; d, a) - x/phi(d)| <= sqrt(x) * (log^2 x/(8*pi) + log d*log x/(2*pi) + (3/4)*log x + (1/2)*log d).

The task needs `x/(840*log x)`. Comparing the leading term `sqrt(x)*log^2 x/(8*pi)`:

| x | required | GRH bound | required/bound |
| --- | --- | --- | --- |
| 8.000e+09 | 4.1766e+05 | 1.8505e+06 | 0.2257 |
| 1.000e+10 | 5.1702e+05 | 2.1096e+06 | 0.2451 |
| 2.000e+10 | 1.0038e+06 | 3.1657e+06 | 0.3171 |
| 5.000e+10 | 2.4162e+06 | 5.3996e+06 | 0.4475 |
| 1.000e+11 | 4.7002e+06 | 8.0719e+06 | 0.5823 |
| 2.000e+11 | 9.1499e+06 | 1.2049e+07 | 0.7594 |
| 3.500e+11 | 1.5675e+07 | 1.6632e+07 | 0.9425 |
| 4.000e+11 | 1.7825e+07 | 1.7959e+07 | 0.9925 |
| 5.000e+11 | 2.2097e+07 | 2.0416e+07 | 1.0823 |
| 1.000e+12 | 4.3085e+07 | 3.0378e+07 | 1.4183 |

The two curves cross at `x ~ 3.5e11`; below that point every GRH-type bound of this shape
is *larger* than the required 840 error, so no proof that routes through `GmUnsmoothPsiAp`
can establish the task there. (Adding the `log d`, `log x` terms only makes the GRH side bigger.)

## 3. The certificate route cannot reach it either

`Task51ebe2106a7ce7d12ca5fbcf` covers a window of width 2e9 in 1,681,267 bytes, i.e. about
`8.406e-04` bytes per unit of width. Covering `(1e10, 1e12)` (width ~9.9e11) at the same
density needs about **832.2 MB**, two orders of magnitude above the 2 MiB file cap.

## 4. Consequence and suggestions

The band children in the pool that request `x` inside `(1e10, 1e12]` are effectively
unprovable with the inputs the desk ships; claiming them can only end in `release missing_lemma`.
Suggested repairs, in increasing order of effort:

1. restrict the affected children to `x <= 1e10` (the certificate regime);
2. on `(1e10, 1e12)` replace 840 by the available GRH shape (a weaker, provable statement);
3. split at `x ~ 3.5e11`: require 840 only above the crossing point and a corrected constant below.

*(Numbers reproducible with `scripts/grh_arith.py` and the table above; the earlier square-packing
report `DESK_BUG.md` is the same kind of issue: a task constant that the shipped toolchain
cannot reach.)*


## 5. Mechanical coverage check (added 13:58)

Extracting the frozen statement out of every `Task*.lean` under `lean/Conjectures/` that mentions the
`(n : ℝ)/(840*Real.log n)` shape yields **exactly 7 declarations in 4 distinct modules**:

| module | range of the statement variable | file size |
| --- | --- | --- |
| `Task014f4e0f3b36a00d70b79270` | `[8e9, 9e9]` | 2,043,433 B |
| `Task51ebe2106a7ce7d12ca5fbcf` | `[8e9, 1e10]` | 1,681,267 B |
| `Task56fd6579fea9dc11e8ad1611` | `[8e9, 9e9]` and `[8e9, 1e10]` | 2,002,910 B |
| `Taskc984750b9ad88b3a887fe5b2` | `[8e9, 1e10]` (three declarations) | 1,225,757 B |

No other module states the 840 inequality, so the `(1e10, 1e12]` segment is empty **by mechanical
enumeration of the repository**, not just by memory of the file list.
