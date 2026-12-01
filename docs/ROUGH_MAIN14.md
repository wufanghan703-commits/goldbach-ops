# RoughMain14: the r = 14 conjunct, formalised (verified)

`artifacts/RoughMain14.lean` builds (`lake build Conjectures.Goldbach.RoughMain14`,
exit 0, 155 s after dependencies).

    theorem finiteRoughFourteen_of_penalty_bound
      (hpen : forall n, 4 <= n -> Even n -> (n : R) < Real.exp (Real.exp 5) ->
         sum_{p in primeSet n} penalty (n - p) (Real.exp 20) < |primeSet n| * 7.57) :
      forall n, 4 <= n -> Even n -> n < exp (exp 5) ->
         exists p in primeSet n, (n - p).primeFactorsList.length <= 14

Supporting lemmas: `two_mem_primeSet` (2 is always in the set), `card_primeSet_pos`,
`exp_five_lt : Real.exp 5 < 148.6` (via `Real.exp_one_lt_d9` and `pow_lt_pow_left₀`),
`log_lt_exp_five`, `pen_log_div_le` (the size bound `log(n-p)/log(e^20) <= 7.43`).

So the `r = 14` half of `L-goldbach-finite-rough-four-fourteen` is now a Lean theorem
whose only unproved input is the penalty budget inequality. The `r = 4` half is
separately blocked (`docs/SIEVE_GAP.md`).