# LinearIndependenceLog2Pi2

Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of *The Linear Independence of $1$, $\log 2$, and $\pi^2$* by Prince Anand.

## Main Theorems

Both target statements are locked in `comparator/Challenge.lean` (SHA-256 checksums in `statement_lock.sha256`) and proved unconditionally in `LinearIndependenceLog2Pi2/MainTheorem.lean` (exported via `comparator/Solution.lean`):

- **`LinearIndependenceLog2Pi2.unified_dilog_linear_independent`** (Theorem 1.1):
  For every integer $z \in \mathbb{Z} \setminus \{0, 1, 2\}$, the three real numbers $1$, $\log(1 - 1/z)$, and $\mathrm{Li}_2(1/z)$ are linearly independent over $\mathbb{Q}$.
- **`LinearIndependenceLog2Pi2.log2_pi2_corollary`** (Corollary 1.2):
  The three real numbers $1$, $\log 2$, and $\pi^2$ are linearly independent over $\mathbb{Q}$; in particular, $\pi^2 / \log 2$ and $\log 2 + \pi^2$ are irrational.

## Axioms & Kernel Hygiene

- **Zero `sorry`s, zero external axioms, zero `native_decide`**, and no `admit`, `unsafe`, `partial`, or `skipKernelTC` outside `comparator/Challenge.lean`.
- Both main theorems depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, verified by `LinearIndependenceLog2Pi2/AuditAxioms.lean`.

## Repository Layout

- `comparator/ChallengeDefs.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean`, `comparator.json`, `statement_lock.sha256` — Comparator statement lock and solution export.
- `LinearIndependenceLog2Pi2/DilogBasics.lean` — Dilogarithm evaluations (`dilog_zero`, `dilog_one`, `dilog_neg_one`), Niven irrationality of $e^k$, `log_rat_ne_rat`, and `corollary_of_unified`.
- `LinearIndependenceLog2Pi2/ContourCore.lean`, `RectResidue.lean`, `ContourRepresentation.lean` — Rectangle residue engine and Proposition 2.4 contour representations on $\gamma_+$ ($z \ge 3$) and $\gamma_-$ ($z \le -1$, including $z = -1$).
- `LinearIndependenceLog2Pi2/AlgebraicNonvanishing.lean`, `HankelDefs.lean`, `ExactOddIntegral.lean`, `PrimeNumberTheorem.lean`, `QadicNonvanishing.lean`, `LocalPadicBounds.lean`, `TotalArithmetic.lean` — Hankel determinant nonvanishing, $p$-adic valuations, self-contained zero-axiom Chebyshev PNT, exact rational integral $I_{\mathrm{odd}}$, and Proposition 5.3.
- `LinearIndependenceLog2Pi2/LogPotentialCore.lean`, `SaffTotikAndHeine.lean`, `StirlingAndFrostman.lean`, `BinMeasures.lean`, `HeineFrostman.lean` — Heine determinant inequality, Lemma 6.1, discrete Frostman inequality, piecewise-uniform bin measures, and Proposition 6.4.
- `LinearIndependenceLog2Pi2/FixedPointCert.lean`, `IntervalCertPosCore.lean`, `IntervalCertZ3*.lean`, `IntervalCertZ4.lean`, `IntervalCertNegCore.lean`, `IntervalCertZm1*.lean`, `IntervalCertZm2.lean` — Kernel-verified fixed-point interval arithmetic (`Eq.refl true` / `decide`) certifying Proposition 7.3 across all four regimes ($z = 3$, $z \ge 4$, $z = -1$, $z \le -2$).
- `LinearIndependenceLog2Pi2/MainTheorem.lean`, `AuditAxioms.lean`, `SanityChecks.lean` — Final theorem assembly, `#print axioms` audit, and instantiation checks.

## Building & Verifying

```bash
sha256sum -c statement_lock.sha256
lake build LinearIndependenceLog2Pi2 Solution
lake env lean LinearIndependenceLog2Pi2/AuditAxioms.lean
lake env lean LinearIndependenceLog2Pi2/SanityChecks.lean
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
