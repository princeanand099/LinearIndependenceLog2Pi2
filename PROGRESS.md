# Module Inventory

47 library modules under `LinearIndependenceLog2Pi2/` (plus the root aggregator `LinearIndependenceLog2Pi2.lean`), together with standalone comparator modules under `comparator/`.

| Module | Contents |
| :--- | :--- |
| `LinearIndependenceLog2Pi2.DilogBasics` | `dilog_zero`, `dilog_one`, `dilog_neg_one`, Niven's `exp_int_irrational`, `log_rat_ne_rat`, `corollary_of_unified` |
| `LinearIndependenceLog2Pi2.AlgebraicNonvanishing` | `paramA`, `paramB`, `paramC`, `cCoeff`, `harm1`, `harm2`, `Tr`, `Tr_den_dvd` (Lemma 2.2), `P0`–`P3` nonvanishing (Lemma 3.1), `alpha_vandermonde_sum`, `beta_vandermonde_sum` (Lemma 3.4) |
| `LinearIndependenceLog2Pi2.HankelDefs` | `pochPoly`, `RqNumPoly`, `RqDenPoly`, `RqScale`, `quotPoly`, `LqPole`, `LqPoly`, `Lq`, `poleWeight`, `Hpole`, `Hpoly`, `Hq`, `hankelNormProd`, `Jq`, `Q0` |
| `LinearIndependenceLog2Pi2.ContourCore` | `evalC`, `RqC`, `partial_frac_RqC`, `mul_RqC_double_zero` (Lemma 2.1), `TrR`, `hasSum_TrR`, `SwExpanded_eq_Lq`, `trig_bounds_vertical`, `trig_bounds_gamma_plus_horiz`, `trig_bounds_gamma_minus` (Lemma 2.3) |
| `LinearIndependenceLog2Pi2.RectResidue` | `rectInt`, `rectInt_residue_simple`, `rectInt_residue_double`, `rectInt_pi_cot`, `rectInt_pi_sq_div_sin_sq`, `rectInt_pi_div_sin`, `rectInt_pi_sq_cos_div_sin_sq` |
| `LinearIndependenceLog2Pi2.ContourRepresentation` | `WposW`, `WnegX`, `hairpinInt`, `bentInt`, `bentInt_WnegX_one_eq_Sw`, `prop_2_4_contour_pos`, `prop_2_4_contour_neg` (Proposition 2.4) |
| `LinearIndependenceLog2Pi2.QadicNonvanishing` | `IsQInt`, `QValGe`, `qResidue`, Lemmas 3.2–3.3, `hq_det_padicVal_and_ne_zero`, `Jq_ne_zero` (Proposition 3.5) |
| `LinearIndependenceLog2Pi2.LocalPadicBounds` | `PadicValGe`, `binomPoly`, `lem_entry_vp_Epole`, `lem_entry_vp_Epoly` (Lemmas 4.1–4.2), `prop_small_primes_*`, `prop_large_primes_integral` (Proposition 4.3), `prop_scb_discrete`, `prop_scb_phiOdd` (Proposition 4.4) |
| `LinearIndependenceLog2Pi2.PrimeNumberTheorem` | `chebyshev_psi_asymptotic`, `chebyshev_theta_asymptotic`, `pnt_weighted_sum` (Lemma 5.1), `pnt_phiOdd_asymptotic_nat` |
| `LinearIndependenceLog2Pi2.ExactOddIntegral` | `phiOdd`, `I_odd_rat`, `I_odd_rat_lt`, `phiOdd_intervalIntegrable`, `integral_phiOdd` (Lemma 5.2) |
| `LinearIndependenceLog2Pi2.TotalArithmetic` | `neg_log_abs_rat_eq_sum`, `neg_log_abs_Jq_explicit_le`, `prop_5_3_total_arithmetic` (Proposition 5.3) |
| `LinearIndependenceLog2Pi2.LogPotentialCore` | `VR`, `Q_plus`, `Q_minus`, `gammaMinusPt`, `uRay`, `U_seg`, `F_ener`, `u2`, Lemma 7.2, `tail_bound_plus`, `tail_bound_minus_one`, `tail_bound_minus_two` (Lemma 7.1), `prop_6_5_pos`, `prop_6_5_neg` (Proposition 6.4) |
| `LinearIndependenceLog2Pi2.SaffTotikAndHeine` | `heine_det_identity`, `heine_det_norm_le`, `saff_totik_I_1_8`, `saff_totik_I_1_8_noAtoms`, `lemma_6_2_log_lipschitz_general`, `lemma_6_2_gamma_plus`, `lemma_6_2_gamma_minus` (Lemma 6.2) |
| `LinearIndependenceLog2Pi2.StirlingAndFrostman` | `log_hankel_scaling_le`, `log_norm_RqC_le` (Lemma 6.1), `norm_RqC_imag_shift_le`, `circleProbMeasure`, `discrete_frostman_bound` |
| `LinearIndependenceLog2Pi2.BinMeasures` | `nuPos`, `nuNeg`, `logPotential_nuPos`, `logEnergy_nuPos`, `nuPos_log_lipschitz`, `logPotential_nuNeg`, `logEnergy_nuNeg`, `nuNeg_log_lipschitz` |
| `LinearIndependenceLog2Pi2.HeineFrostman` | `prop_6_4_heine_frostman_pos`, `prop_6_4_heine_frostman_neg` (Proposition 6.3) |
| `LinearIndependenceLog2Pi2.FixedPointCert` | Scale-$10^9$ kernel-computable fixed-point interval arithmetic (`Iv`, `fdiv`, `cdiv`, sound `+`, `-`, `*`, `/`, `log`, `arctan`) |
| `LinearIndependenceLog2Pi2.IntervalCertPosCore` | `posPotential`, `posEnergy`, `ivPosEnergy`, `checkPosGrid`, `cert_pos_finalize` |
| `LinearIndependenceLog2Pi2.IntervalCertNegCore` | `U_conj_seg`, `negPotential`, `negEnergy`, `riemann_lower_sum_le_integral`, `ivVRSubPiyBoxHi`, `checkNegStep`, `cert_neg_finalize` |
| `LinearIndependenceLog2Pi2.IntervalCertZ3Part1`, `IntervalCertZ3`, `IntervalCertZ4` | Positive-regime bin measures and kernel-verified certificates `cert_z3`, `cert_z4_base`, `cert_z4_ge` (Proposition 7.3) |
| `LinearIndependenceLog2Pi2.IntervalCertZm1Common`, `IntervalCertZm1Part01`–`Part19`, `IntervalCertZm1`, `IntervalCertZm2` | Negative-regime bin measures and kernel-verified certificates `cert_zm1`, `cert_zm2_base`, `cert_zm2_le` (Proposition 7.3) |
| `LinearIndependenceLog2Pi2.MainTheorem` | `unified_dilog_linear_independent` (Theorem 1.1), `log2_pi2_corollary` (Corollary 1.2) |
| `LinearIndependenceLog2Pi2.AuditAxioms`, `SanityChecks` | `#print axioms` audit and concrete instantiation sanity checks |
