# The Linear Independence of $1$, $\log 2$, and $\pi^2$

Prince Anand · December 2026

We prove in Lean 4 that for every integer $z \in \mathbb{Z} \setminus \{0, 1, 2\}$, the three real numbers

$$
1, \qquad \log\left(1 - \frac{1}{z}\right), \qquad \mathrm{Li}_2\left(\frac{1}{z}\right) = \sum_{k=1}^{\infty} \frac{1}{k^2 z^k}
$$

are linearly independent over $\mathbb{Q}$. Specializing to $z = -1$ yields the $\mathbb{Q}$-linear independence of $1$, $\log 2$, and $\pi^2$, and in particular the irrationality of $\pi^2 / \log 2$ and $\log 2 + \pi^2$.

The proof constructs $C \times C$ Hankel determinants $J_q$ in the $8 : 1 : 5$ parameter regime $(A, B, C) = (4q, (q-1)/2, (5q+1)/2)$, resolves the boundary divergence at $z = -1$ via a rational continuation and a bent-contour integral representation, establishes $q$-adic nonvanishing $v_q(\det H_q) = \frac{7(q-1)}{2}$ for all primes $q > Q_0(z, d)$, bounds local $p$-adic denominators via binomial-basis scaling and a Schur–Cauchy–Binet bound integrated through the Prime Number Theorem to $I_{\mathrm{odd}} < 0.359292624$, and derives archimedean upper bounds via Heine's determinant identity, Saff–Totik's conditional negative definiteness theorem, and kernel-verified outward-rounded fixed-point interval arithmetic across all four regimes ($z = -1$, $z \le -2$, $z = 3$, and $z \ge 4$).

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorem 1.1 and Corollary 1.2 of the accompanying manuscript ([PDF](Linear%20Independence1_Log2_Pi2.pdf), [LaTeX](linear_independence_1_log2_pi2.tex)) with no hypotheses and no external axioms, including self-contained proofs of Niven's irrationality of $e^a$, rectangle residue calculus, the Prime Number Theorem for Chebyshev's $\psi$ and $\theta$, Saff–Totik Theorem I.1.8, Heine's determinant identity, and outward-rounded fixed-point integer interval arithmetic (scale $10^9$).

*Note on the manuscript:* Because the Lean 4 formalization was completed after the manuscript was originally drafted, the accompanying PDF/LaTeX write-up may still contain minor repairable errors or discrepancies relative to the formal proof. The manuscript has been synced to the Lean formalization as closely as possible, and community pull requests to further align the exposition with the formal proof are welcome.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 ($\mathbb{Q}$-linear independence for $z \in \mathbb{Z} \setminus \{0, 1, 2\}$) | `LinearIndependenceLog2Pi2.unified_dilog_linear_independent` | `LinearIndependenceLog2Pi2/MainTheorem.lean`, `comparator/Challenge.lean` |
| Corollary 1.2 ($1, \log 2, \pi^2$ and irrationality of $\pi^2/\log 2$, $\log 2 + \pi^2$) | `LinearIndependenceLog2Pi2.log2_pi2_corollary` | `LinearIndependenceLog2Pi2/MainTheorem.lean`, `comparator/Challenge.lean` |
| Section 1 (Dilogarithm values, Niven irrationality of $e^a$, $d = 0$ reduction) | `dilog_one`, `dilog_neg_one`, `exp_int_irrational`, `log_rat_ne_rat`, `corollary_of_unified` | `LinearIndependenceLog2Pi2/DilogBasics.lean` |
| Section 2 (Partial fractions, $T_r$, trig bounds, residue engine, Prop. 2.4) | `partial_frac_RqC`, `Tr_den_dvd`, `trig_bounds_gamma_minus`, `rectInt_residue_double`, `prop_2_4_contour_pos`, `prop_2_4_contour_neg` | `LinearIndependenceLog2Pi2/AlgebraicNonvanishing.lean`, `HankelDefs.lean`, `ContourCore.lean`, `RectResidue.lean`, `ContourRepresentation.lean` |
| Section 3 (Polynomials $P_0$–$P_3$, Vandermonde sums, $q$-adic nonvanishing, Prop. 3.5) | `P0_ne_zero`–`P3_ne_zero`, `alpha_vandermonde_sum`, `beta_vandermonde_sum`, `hq_det_padicVal_and_ne_zero`, `Jq_ne_zero` | `LinearIndependenceLog2Pi2/AlgebraicNonvanishing.lean`, `LinearIndependenceLog2Pi2/QadicNonvanishing.lean` |
| Section 4 (Binomial basis, local $p$-adic bounds, Schur–Cauchy–Binet: Props. 4.3–4.4) | `lem_entry_vp_Epole`, `lem_entry_vp_Epoly`, `prop_small_primes_all`, `prop_large_primes_integral`, `prop_scb_discrete`, `prop_scb_phiOdd` | `LinearIndependenceLog2Pi2/LocalPadicBounds.lean` |
| Section 5 (Prime Number Theorem, exact $I_{\mathrm{odd}}$, total arithmetic bound: Prop. 5.3) | `chebyshev_psi_asymptotic`, `chebyshev_theta_asymptotic`, `pnt_weighted_sum`, `integral_phiOdd`, `prop_5_3_total_arithmetic` | `LinearIndependenceLog2Pi2/PrimeNumberTheorem.lean`, `ExactOddIntegral.lean`, `TotalArithmetic.lean` |
| Section 6 (Heine's identity, Saff–Totik I.1.8, Stirling, Frostman, monotonicity: Props. 6.3–6.4) | `heine_det_identity`, `saff_totik_I_1_8`, `lemma_6_2_log_lipschitz_general`, `log_norm_RqC_le`, `discrete_frostman_bound`, `prop_6_4_heine_frostman_pos`, `prop_6_4_heine_frostman_neg`, `prop_6_5_pos`, `prop_6_5_neg` | `LinearIndependenceLog2Pi2/LogPotentialCore.lean`, `SaffTotikAndHeine.lean`, `StirlingAndFrostman.lean`, `BinMeasures.lean`, `HeineFrostman.lean` |
| Section 7 & Appendix A (Tail bounds, fixed-point interval arithmetic, Prop. 7.3) | `tail_bound_plus`, `tail_bound_minus_one`, `tail_bound_minus_two`, `cert_z3`, `cert_z4_ge`, `cert_zm1`, `cert_zm2_le` | `LinearIndependenceLog2Pi2/FixedPointCert.lean`, `IntervalCertPosCore.lean`, `IntervalCertNegCore.lean`, `IntervalCertZ3*.lean`, `IntervalCertZ4.lean`, `IntervalCertZm1*.lean`, `IntervalCertZm2.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/LinearIndependenceLog2Pi2.git
cd LinearIndependenceLog2Pi2
lake exe cache get
lake build LinearIndependenceLog2Pi2 Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean LinearIndependenceLog2Pi2/AuditAxioms.lean
lake env lean LinearIndependenceLog2Pi2/SanityChecks.lean
lake comparator
```

`LinearIndependenceLog2Pi2/AuditAxioms.lean` checks axiom dependencies for both main theorems (`propext`, `Classical.choice`, `Quot.sound`); `LinearIndependenceLog2Pi2/SanityChecks.lean` checks non-vacuous instantiations; `lake comparator` checks the standalone challenge statements `LinearIndependenceLog2Pi2.unified_dilog_linear_independent` and `LinearIndependenceLog2Pi2.log2_pi2_corollary` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (47 library modules).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026LinearIndependenceLog2Pi2,
  author       = {Prince Anand},
  title        = {{The Linear Independence of $1$, $\log 2$, and $\pi^2$}},
  howpublished = {\url{https://github.com/princeanand099/LinearIndependenceLog2Pi2}},
  month        = {December},
  year         = {2026}
}
```
