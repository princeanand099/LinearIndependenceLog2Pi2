# Proof Architecture

1. **Dilogarithm Basics and $d = 0$ Reduction (Section 1)**
   - `DilogBasics` evaluates `dilog_zero`, `dilog_one` ($\pi^2/6$), and `dilog_neg_one` ($-\pi^2/12$), proves the irrationality of $e^a$ for $a \in \mathbb{Z} \setminus \{0\}$ via Niven's integral method (`exp_int_irrational`), deduces the $d = 0$ reduction `log_rat_ne_rat`, and proves `corollary_of_unified` deriving Corollary 1.2 from Theorem 1.1 at $z = -1$.

2. **Rational Functions, Analytic Continuation, and Bent-Contour Representations (Section 2)**
   - `AlgebraicNonvanishing` and `HankelDefs` define the $8 : 1 : 5$ parameters $(A, B, C)$, residues `cCoeff`, truncated harmonic sums `harm1`/`harm2`, rational continuation `Tr` (`Tr_den_dvd`, Lemma 2.2), rational functional `Lq = LqPole + LqPoly`, Hankel matrices `Hpole`, `Hpoly`, `Hq`, normalized determinant `Jq`, and prime threshold `Q0`.
   - `ContourCore` proves partial fractions and double zeros of $R_q(t)$ (`partial_frac_RqC`, `mul_RqC_double_zero`, Lemma 2.1), series identification and continuity of `TrR` (Lemma 2.2), and uniform trigonometric bounds on $\gamma_+$, $\gamma_-$, and vertical segments (`trig_bounds_vertical`, `trig_bounds_gamma_plus_horiz`, `trig_bounds_gamma_minus`, Lemma 2.3).
   - `RectResidue` constructs a self-contained rectangle residue engine (`rectInt`, `rectInt_residue_simple`, `rectInt_residue_double`) and evaluates all four trigonometric kernel residues.
   - `ContourRepresentation` establishes Proposition 2.4 (`prop_2_4_contour_pos` on $\gamma_+$ for $z \ge 3$ and `prop_2_4_contour_neg` on $\gamma_-$ for all $z \le -1$, including $z = -1$ via dominated convergence as $x \to 1^+$).

3. **$q$-adic Nonvanishing of the Hankel Determinants (Section 3)**
   - `AlgebraicNonvanishing` proves that $`P_0, P_1, P_2, P_3`$ have no integer roots (`P0_ne_zero`–`P3_ne_zero`, Lemma 3.1) and establishes the weighted Vandermonde identities `alpha_vandermonde_sum` and `beta_vandermonde_sum` (Lemma 3.4).
   - `QadicNonvanishing` proves $`v_q((H_{\mathrm{poly}})_{i,j}) \ge 4`$ (Lemma 3.2), expands pole weights across residue classes mod $q$ (Lemma 3.3), and combines Laplace–Cauchy–Binet with Schur polynomial integrality to establish $`v_q(\det H_q) = \frac{7(q-1)}{2}`$ (`hq_det_padicVal_and_ne_zero`) and `Jq_ne_zero` for every prime $q > Q_0(z, d)$ (Proposition 3.5).

4. **Local $p$-adic Bounds, Prime Number Theorem, and Total Arithmetic Bound (Sections 4–5)**
   - `LocalPadicBounds` introduces the binomial-basis matrix $`E_q = U H_q U^{\mathsf{T}}`$, proves entrywise $p$-adic bounds (`lem_entry_vp_Epole`, `lem_entry_vp_Epoly`, Lemmas 4.1–4.2), symmetric $(z - 1)$-adic diagonal scaling and large-prime integrality (`prop_small_primes_all`, `prop_small_primes_not_dvd`, `prop_medium_primes_uniform`, `prop_large_primes_integral`, Proposition 4.3), and the Schur–Cauchy–Binet prime-valuation bound (`prop_scb_discrete`, `prop_scb_phiOdd`, Proposition 4.4).
   - `PrimeNumberTheorem` proves Chebyshev's $\psi(x) \sim x$ and $\theta(x) \sim x$ (`chebyshev_psi_asymptotic`, `chebyshev_theta_asymptotic`) from Mathlib's $\zeta(s)$ nonvanishing on $\mathrm{Re}(s) \ge 1$ and derives the piecewise-continuous PNT summation lemma (`pnt_weighted_sum`, `pnt_phiOdd_asymptotic_nat`, Lemma 5.1).
   - `ExactOddIntegral` defines `phiOdd` and evaluates its exact rational integral `I_odd_rat = 26158685570440761934604905514539 / 72806074651135782083622816921600 < 0.359292624` (`integral_phiOdd`, `I_odd_rat_lt`, Lemma 5.2).
   - `TotalArithmetic` combines the four prime ranges via the rational product formula (`neg_log_abs_rat_eq_sum`) to establish Proposition 5.3 (`prop_5_3_total_arithmetic`).

5. **Heine–Frostman Upper Bounds and Monotonicity (Section 6)**
   - `LogPotentialCore` defines $V_R$, $Q_z^+$, $Q_z^-$, `gammaMinusPt`, single-segment potentials `U_seg`, mutual energy antiderivative `F_ener`, unimodality and critical point $u_2 = (15 + \sqrt{33})/96$ (Lemma 7.2), analytic tail bounds (Lemma 7.1), and uniform monotonicity reducing $z \ge 4$ to $z = 4$ and $z \le -2$ to $z = -2$ (`prop_6_5_pos`, `prop_6_5_neg`, Proposition 6.4).
   - `SaffTotikAndHeine` proves Heine's determinant identity (`heine_det_identity`, `heine_det_norm_le`), an axiom-free proof of Saff–Totik Theorem I.1.8 (`saff_totik_I_1_8`, `saff_totik_I_1_8_noAtoms`), and uniform log-Lipschitz continuity of $U^\nu$ (`lemma_6_2_log_lipschitz_general`, `lemma_6_2_gamma_plus`, `lemma_6_2_gamma_minus`, Lemma 6.2).
   - `StirlingAndFrostman` proves uniform Stirling bounds (`log_norm_RqC_le`, Lemma 6.1), factorial scaling (`log_hankel_scaling_le`), and the circle-smoothed discrete Frostman inequality (`discrete_frostman_bound`).
   - `BinMeasures` and `HeineFrostman` construct Borel probability measures `nuPos` and `nuNeg` for rational bin configurations and prove Proposition 6.3 (`prop_6_4_heine_frostman_pos`, `prop_6_4_heine_frostman_neg`).

6. **Kernel-Verified Interval Certification and Main Theorem (Section 7)**
   - `FixedPointCert`, `IntervalCertPosCore`, and `IntervalCertNegCore` implement sound, kernel-computable outward-rounded fixed-point integer interval arithmetic at scale $S = 10^9$ (zero `native_decide`).
   - `IntervalCertZ3Part1`, `IntervalCertZ3`, `IntervalCertZ4`, `IntervalCertZm1Common`, `IntervalCertZm1Part01`–`Part19`, `IntervalCertZm1`, and `IntervalCertZm2` certify strictly negative net exponents in all four regimes (`cert_z3`, `cert_z4_ge`, `cert_zm1`, `cert_zm2_le`, Proposition 7.3).
   - `MainTheorem` assembles the contradiction across all four regimes and the $d = 0$ reduction to prove `unified_dilog_linear_independent` (Theorem 1.1) and `log2_pi2_corollary` (Corollary 1.2).

7. **Verification**
   - `AuditAxioms` prints axiom dependencies for `unified_dilog_linear_independent` and `log2_pi2_corollary`.
   - `SanityChecks` verifies concrete non-vacuous instantiations at $z = 3$, $z = -2$, and Corollary 1.2.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), the locked zero-hypothesis statements (`Challenge.lean`), and the re-export entry point (`Solution.lean`) checked by `lake comparator`.
