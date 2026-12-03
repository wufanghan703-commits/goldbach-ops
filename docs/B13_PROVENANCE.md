# B13 artifacts: provenance and reproduction

This file records the origin of every Lean artifact published under
`artifacts/b13/`, so that reviewers can verify that no proof, lemma or
module depends on undisclosed third-party material.

## Provenance

- All files below were written in this workspace (DeepSeek Harness session, agent `lead`,
  identity `wufanghan703-commits`) on 2026-12-02 and 2026-12-03, except where a file
  explicitly names a quoted external result in its header comment.
- External mathematical facts used are *statements* from the public literature (Duke–
  Friedlander–Iwaniec 1997 etc.) cited in `docs/B13_WHAT_REMAINS.md`; no external proof
  text or proof script was copied into any Lean file.
- Every file was compiled in the pinned environment (Lean 4.36.0, Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `lake env lean` or
  `lake build Conjectures.Goldbach.<Name>` and reached exit code 0.
- Every file passes the desk static guard (imports only at the top, no `sorry`/`axiom`/
  `native_decide`, no double quotes, no disallowed options); the checker used is
  `tools/guard_audit.py`; the audit result was 31/31 ok at the time of writing.

## Inventory

| file | bytes | imports | main declarations |
| --- | --- | --- | --- |
| `B13CrtClass.lean` | 4293 | Conjectures.Goldbach.B13CrtCount3, Conjectures.Goldbach.B13CrtTwoSided | `div_le_div_add_one`, `card_class_shift_le`, `card_displacement_le` |
| `B13CrtCount.lean` | 2780 | Mathlib | `card_filter_dvd_le` |
| `B13CrtCount2.lean` | 2527 | Mathlib | `card_le_of_pairwise_modEq` |
| `B13CrtCount3.lean` | 2319 | Mathlib | `card_filter_modEq_le` |
| `B13CrtDeviation.lean` | 5139 | Mathlib, Conjectures.Goldbach.B13CrtGeneral, Conjectures.Goldbach.B13CrtLower | `card_close_main`, `abs_sum_dev_le`, `abs_double_sum_dev_le`, `abs_edge_main_le` |
| `B13CrtExist.lean` | 1442 | Mathlib | `applied`, `exists_solution` |
| `B13CrtGeneral.lean` | 3776 | Mathlib, Conjectures.Goldbach.B13CrtCount2 | `lcm_dvd_sub`, `modEq_lcm`, `card_dvd_le`, `C_le_edge` |
| `B13CrtLower.lean` | 3711 | Mathlib, Conjectures.Goldbach.B13CrtWindowHit | `card_ge_window` |
| `B13CrtPeriod.lean` | 793 | Mathlib | `add_lcm_mem` |
| `B13CrtResidue.lean` | 1781 | Mathlib | `lcm_dvd_sub`, `modEq_lcm` |
| `B13CrtShape.lean` | 3433 | Mathlib, Conjectures.Goldbach.B13CrtGeneral, Conjectures.Goldbach.B13CrtDeviation, Conjectures.Goldbach.B13FarCountHit | `filter_window_eq_ico`, `filter_window_dvd_eq_ico`, `C_le_one_window`, `C_le_main_window`, `C_close_main_window` |
| `B13CrtTwoSided.lean` | 3220 | Mathlib | `card_filter_modEq_eq` |
| `B13CrtWindow.lean` | 1763 | Conjectures.Goldbach.B13CrtCount2, Conjectures.Goldbach.B13CrtCount3 | `card_window_add_le` |
| `B13CrtWindowHit.lean` | 2421 | Mathlib, Conjectures.Goldbach.B13CrtExist | `exists_in_window` |
| `B13DisplacementEnergy.lean` | 6781 | Mathlib | `energyf`, `meanf`, `Saving`, `EnergyMeanSmall`, `DisplacementSmall`, `saving_of_energy_mean_of_displacement` |
| `B13DisplacementTransfer.lean` | 4161 | Conjectures.Goldbach.B13StatementBridge, Conjectures.Goldbach.B13PointTaskReal, Conjectures.Goldbach.B13SavingClosure, Conjectures.Goldbach.B13DisplacementEnergy | `displacementSmall_of_distance`, `displacementSmall_iff_source` |
| `B13EdgeCutoff.lean` | 1465 | Mathlib | `edge`, `not_edge_lt_and`, `C_eq_zero_of_two_edge_ge` |
| `B13FPrimeDrift.lean` | 10560 | Mathlib | `FPrime`, `abs_term_le_log`, `abs_FPrime_sub_le` |
| `B13FarCountHit.lean` | 2880 | Mathlib, Conjectures.Goldbach.B13CrtCount2 | `card_hit_le_one` |
| `B13PointReductionAbstract.lean` | 5797 | Mathlib | `energyf`, `meanf`, `PointConc`, `Saving`, `WindowMeanSmall`, `meanf_nonneg` |
| `B13PointTaskReal.lean` | 4479 | Conjectures.Goldbach.B13PointReductionAbstract, Conjectures.Goldbach.B13ResidualShortWindowConcentration | `meanf_eq_desk`, `energyf_eq_desk`, `windowMeanSmall_frozenResidual`, `saving_of_saving_frozenResidual`, `saving_frozenResidual_of_saving_source`, `task_iff_saving_source` |
| `B13RowDisplacement.lean` | 1627 | Mathlib, Conjectures.Goldbach.B13FarCountHit | `C`, `C_le_one`, `int_displacement_le_one`, `card_inter_eq_card_sub_sdiff` |
| `B13SavingAdd.lean` | 1544 | Conjectures.Goldbach.B13PointReductionAbstract | `saving_add`, `saving_neg`, `saving_sum4` |
| `B13SavingClosure.lean` | 2778 | Mathlib | `saving`, `saving_zero`, `saving_neg`, `saving_add`, `saving_sub`, `saving_smul` |
| `B13StatementBridge.lean` | 15384 | Conjectures.Goldbach.B13PointTaskReal | `statementTarget`, `statementTarget_iff_pointConc`, `statementTarget_iff_saving_source`, `statementTarget_of_saving`, `statementTarget_of_saving_source`, `statementTarget_of_frozenParts_savings` |
| `B13TaskDisplacement.lean` | 6139 | Conjectures.Goldbach.B13StatementBridge, Conjectures.Goldbach.B13PointTaskReal, Conjectures.Goldbach.B13SavingClosure, Conjectures.Goldbach.B13DisplacementEnergy | `saving_source_of_saving_frozenResidual`, `statementTarget_of_displacement`, `energy_mean_eq_desk`, `energyMeanSmall_frozenResidual`, `statementTarget_of_displacement_only`, `meanf_eq_reduction` |
| `B13WeightDrift.lean` | 3003 | Mathlib | `sum_divisors_filter_diff`, `abs_sum_divisors_filter_diff_le` |
| `B13WeightDrift3.lean` | 4960 | Mathlib, Conjectures.Goldbach.B13FPrimeDrift | `muWeight`, `rowWeight`, `muWeight_drift`, `rowWeight_drift` |
| `B13XCard.lean` | 1564 | Mathlib, Conjectures.Goldbach.B13XDrift | `card_Xf_le` |
| `B13XDrift.lean` | 4178 | Mathlib | `InX`, `Xf`, `mem_Xf_iff`, `InX_drift_left`, `InX_drift_right`, `Xf_mono_U` |
| `B13XDriftCount.lean` | 5220 | Conjectures.Goldbach.B13XDrift | `fiber_card_le`, `drift_card_le` |

## Reproduction recipe

```
cd <clone>/lean
$env:GIT_CONFIG_COUNT='0'
lake build Conjectures.Goldbach.B13TaskDisplacement      # full reduction chain
lake env lean Conjectures/Goldbach/B13BlackBoxInterface.lean
```

The reduction chain is:
`statementTarget <-> PointConc frozenResidual <-> saving source <-> DisplacementSmall frozenResidual`
(see `B13StatementBridge.lean`, `B13PointTaskReal.lean`, `B13TaskDisplacement.lean`,
`B13DisplacementTransfer.lean`).
