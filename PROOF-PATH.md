# Proof Path: Manuscript to Lean 4 Correspondence

This document maps each section and result of *The Linear Independence of $1$, $\log 2$, and $\pi^2$* ([`Linear Independence1_Log2_Pi2.pdf`](Linear%20Independence1_Log2_Pi2.pdf), [`linear_independence_1_log2_pi2.tex`](linear_independence_1_log2_pi2.tex)) to its formalization in `LinearIndependenceLog2Pi2/`.

## Locked Target Statements

| Manuscript | Lean File | Declaration |
| :--- | :--- | :--- |
| Dilogarithm $\mathrm{Li}_2(w)$ | `comparator/ChallengeDefs.lean` | `LinearIndependenceLog2Pi2.dilog` |
| Theorem 1.1 | `comparator/Challenge.lean`, `MainTheorem.lean` | `LinearIndependenceLog2Pi2.unified_dilog_linear_independent` |
| Corollary 1.2 | `comparator/Challenge.lean`, `MainTheorem.lean` | `LinearIndependenceLog2Pi2.log2_pi2_corollary` |

## Section-by-Section Module Map

### Section 1: Introduction & $d = 0$ Reduction
- `LinearIndependenceLog2Pi2/DilogBasics.lean`:
  - `dilog_zero`, `dilog_one`, `dilog_neg_one` ($\mathrm{Li}_2(-1) = -\pi^2/12$).
  - `exp_int_irrational` (Niven's elementary proof that $e^a \notin \mathbb{Q}$ for $a \in \mathbb{Z} \setminus \{0\}$).
  - `log_rat_ne_rat` ($d = 0$ reduction: $a + b\log(1 - 1/z) \neq 0$ for $(a, b) \neq (0, 0)$).
  - `corollary_of_unified` (deduction of Corollary 1.2 from Theorem 1.1 at $z = -1$).

### Section 2: Rational Functions, Analytic Continuation, and Bent-Contour Representations
- `LinearIndependenceLog2Pi2/AlgebraicNonvanishing.lean`: Parameters `paramA`, `paramB`, `paramC`, coefficients `cCoeff`, harmonic sums `harm1`, `harm2`, rational continuation `Tr` (Lemma 2.2), nonvanishing polynomials `P0`–`P3`, and Vandermonde identities.
- `LinearIndependenceLog2Pi2/HankelDefs.lean`: `pochPoly`, `RqNumPoly`, `RqDenPoly`, `RqScale`, `quotPoly`, `LqPole`, `LqPoly`, `Lq`, `Hpole`, `Hpoly`, `Hq`, `hankelNormProd`, `Jq`, `Q0`.
- `LinearIndependenceLog2Pi2/ContourCore.lean`: Lemmas 2.1, 2.2, and 2.3 (`trig_bounds_vertical`, `trig_bounds_gamma_plus_horiz`, `trig_bounds_gamma_minus`).
- `LinearIndependenceLog2Pi2/RectResidue.lean`: Self-contained zero-axiom rectangle residue engine (`rectInt` and all four trigonometric kernel residue identities).
- `LinearIndependenceLog2Pi2/ContourRepresentation.lean`: Proposition 2.4 (`prop_2_4_contour_pos` on $\gamma_+$, `prop_2_4_contour_neg` on $\gamma_-$ for all $z \le -1$, including $z = -1$ by dominated convergence).

### Section 3: Nonvanishing of the Hankel Determinants
- `LinearIndependenceLog2Pi2/QadicNonvanishing.lean`: Lemmas 3.1–3.4 and Proposition 3.5 (`hq_det_padicVal_and_ne_zero`, `Jq_ne_zero`).

### Section 4: Local $p$-adic Estimates for $J_q$
- `LinearIndependenceLog2Pi2/LocalPadicBounds.lean`: Binomial-basis matrix `det_EqMat`, Lemmas 4.1–4.2, Proposition 4.3 (`prop_small_primes_*`), and Proposition 4.4 (`prop_medium_primes_uniform`, `prop_large_primes_integral`, `prop_scb_phiOdd`).

### Section 5: Summation over Primes and Total Arithmetic Bound
- `LinearIndependenceLog2Pi2/PrimeNumberTheorem.lean`: Self-contained zero-axiom Prime Number Theorem (`chebyshev_psi_asymptotic`, `chebyshev_theta_asymptotic`) and Lemma 5.1 (`pnt_weighted_sum`, `pnt_phiOdd_asymptotic_nat`).
- `LinearIndependenceLog2Pi2/ExactOddIntegral.lean`: `phiOdd`, exact rational constant `I_odd_rat = 26158685570440761934604905514539 / 72806074651135782083622816921600`, and Lemma 5.2 (`integral_phiOdd`).
- `LinearIndependenceLog2Pi2/TotalArithmetic.lean`: Proposition 5.3 (`prop_5_3_total_arithmetic`) via the rational product formula (`neg_log_abs_rat_eq_sum`).

### Section 6: Analytic Upper Bounds via Heine's Formula and Frostman's Inequality
- `LinearIndependenceLog2Pi2/LogPotentialCore.lean`: `VR`, `Q_plus`, `Q_minus`, `gammaMinusPt`, `uRay`, `U_seg`, `F_ener`, `G_conj`, `E_up_plus`, `E_up_minus`, Proposition 6.4 monotonicity (`prop_6_5_pos`, `prop_6_5_neg`), and Lemma 7.1 tail bounds (`tail_bound_plus`, `tail_bound_minus_one`, `tail_bound_minus_two`).
- `LinearIndependenceLog2Pi2/SaffTotikAndHeine.lean`: Heine's determinant identity (`heine_det_identity`, `heine_det_norm_le`), axiom-free Saff–Totik Theorem I.1.8 (`saff_totik_I_1_8`, `saff_totik_I_1_8_noAtoms`), and Lemma 6.2 log-Lipschitz regularity (`lemma_6_2_gamma_plus`, `lemma_6_2_gamma_minus`).
- `LinearIndependenceLog2Pi2/StirlingAndFrostman.lean`: Elementary Stirling bounds, `log_hankel_scaling_le`, Lemma 6.1 (`log_norm_RqC_le`), imaginary-shift bound (`norm_RqC_imag_shift_le`), and Discrete Frostman Inequality (`discrete_frostman_bound`).
- `LinearIndependenceLog2Pi2/BinMeasures.lean`: Piecewise-uniform rational bin probability measures `nuPos` and `nuNeg` with full potential, energy, and log-Lipschitz properties.
- `LinearIndependenceLog2Pi2/HeineFrostman.lean`: Proposition 6.3 (`prop_6_4_heine_frostman_pos` for $z \ge 3$ and `prop_6_4_heine_frostman_neg` for $z \le -1$).

### Section 7 & Appendix A: Tail Bounds, Interval Certification, and Main Assembly
- `LinearIndependenceLog2Pi2/FixedPointCert.lean`: Kernel-computable outward-rounded fixed-point integer interval arithmetic (scale $S = 10^9$, zero `native_decide`).
- `LinearIndependenceLog2Pi2/IntervalCertPosCore.lean`, `IntervalCertZ3Part1.lean`, `IntervalCertZ3.lean`, `IntervalCertZ4.lean`: Positive-regime Proposition 7.3 certifications (`cert_z3`, `cert_z4_base`, `cert_z4_ge`).
- `LinearIndependenceLog2Pi2/IntervalCertNegCore.lean`, `IntervalCertZm1Common.lean`, `IntervalCertZm1Part01.lean`–`Part19.lean`, `IntervalCertZm1.lean`, `IntervalCertZm2.lean`: Negative-regime Proposition 7.3 certifications (`cert_zm1`, `cert_zm2_base`, `cert_zm2_le`).
- `LinearIndependenceLog2Pi2/MainTheorem.lean`, `LinearIndependenceLog2Pi2.lean`, `comparator/Solution.lean`: Final contradiction assembly of Theorem 1.1 and Corollary 1.2.
- `LinearIndependenceLog2Pi2/AuditAxioms.lean`, `LinearIndependenceLog2Pi2/SanityChecks.lean`: Axiom audit and instantiation sanity checks.
