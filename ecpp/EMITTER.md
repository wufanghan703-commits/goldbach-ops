# ECPP -> Lean emitter (status: rows verified, assembly pending)

`emit_ecpp_lean.py` (with `steps_to_json.py`) converts a PARI `primecert` JSON dump into a
Lean certificate for `Rfc11Top316Batch.Row` lists:

1. `gp -q -f dump.gp > dump.txt` with `print("STEP",i,"=",v[i])` per step.
2. `python steps_to_json.py dump.txt steps.json`
3. `python emit_ecpp_lean.py steps.json Cert.lean`

It computes `a4=a`, `a6=y^2-x^3-a*x (mod N)`, `discInv=(4a4^3+27a6^2)^{-1} mod N`,
and `Q = s*P` by binary double-and-add (repeated addition is infeasible: s can be ~6.8e10).

Verified: the 6 rows for `10^72+39` reproduce exactly the values of the kernel-checked
`Ecpp72.lean` (see `Ecpp72_gen_example.lean`).

Open: the emitted terminal-primality block must match `Rfc11Top316AnchorBank`'s
`prime_of_checked_rows` argument order/attributes; the hand-written `Ecpp72.lean`
(commit 51c02a2, 4167 jobs) works, the generator's assembly is still being aligned.