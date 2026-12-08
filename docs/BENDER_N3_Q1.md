# Bender n=3, q ≡ 1 (mod 3): complete slice (2026-12-08)

`artifacts/bender/BenderN3Q1.lean` (kernel-verified, `lake env lean` exit 0) proves:

```lean
theorem bender_three_q1 {q : Nat} [Fact q.Prime] (hq : 11 ≤ q) (h3 : 3 ∣ q - 1)
    (a b c : ZMod q) :
    ∃ g h : Polynomial (ZMod q), g.Monic ∧ Irreducible g ∧ g.natDegree = 3 ∧
      h.Monic ∧ Irreducible h ∧ h.natDegree = 2 ∧
      X^3 + C a * X^2 + C b * X + C c = g + h
```

Ingredients (all in the same file):
- `BenderCnt.card_cubeImage` / `card_sqImage` / `card_nonCube` / `card_nonSquare`:
  nonzero cubes `(q-1)/3`, nonzero squares `(q-1)/2`, non-cubes `2(q-1)/3`, non-squares `(q-1)/2`;
- `BenderCnt.exists_beta (hq : 11 ≤ q) (h3 : 3 ∣ q - 1) (K : ZMod q)`:
  affine pigeonhole `∃β, (¬∃v, v³ = -β) ∧ (¬∃w, w² = K + 4β)`
  (counts `2(q-1)/3` plus `(q-1)/2` exceed `q` for `q > 7`);
- `BenderN3.bender_three_of_shift`: cube-shift construction with
  `α = (1-a)/3`, `β` from the pigeonhole, `K = (b-3α²)² - 4c - 4α³`.

Open: `q ≡ 2 (mod 3)` (cube map is bijective there, the pigeonhole degenerates),
and general `n` (Bender's sieve argument).