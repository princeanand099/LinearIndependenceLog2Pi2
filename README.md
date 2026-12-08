# LinearIndependenceLog2Pi2

Formal verification in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) of Prince Anand's manuscript *The Linear Independence of $1$, $\log 2$, and $\pi^2$*.

## Manuscript

- **PDF**: [`Linear Independence1_Log2_Pi2.pdf`](Linear%20Independence1_Log2_Pi2.pdf)
- **LaTeX Source**: [`linear_independence_1_log2_pi2.tex`](linear_independence_1_log2_pi2.tex)

## Main Results

Both target statements are locked in [`comparator/Challenge.lean`](comparator/Challenge.lean) (with SHA-256 checksums in [`statement_lock.sha256`](statement_lock.sha256)) and proved unconditionally in [`LinearIndependenceLog2Pi2/MainTheorem.lean`](LinearIndependenceLog2Pi2/MainTheorem.lean) (exported via [`comparator/Solution.lean`](comparator/Solution.lean)):

- **`LinearIndependenceLog2Pi2.unified_dilog_linear_independent`** (Theorem 1.1):
  For every integer $z \in \mathbb{Z} \setminus \{0, 1, 2\}$, the three real numbers $1$, $\log(1 - 1/z)$, and $\mathrm{Li}_2(1/z)$ are linearly independent over $\mathbb{Q}$.
- **`LinearIndependenceLog2Pi2.log2_pi2_corollary`** (Corollary 1.2):
  The three real numbers $1$, $\log 2$, and $\pi^2$ are linearly independent over $\mathbb{Q}$; in particular, $\pi^2 / \log 2$ and $\log 2 + \pi^2$ are irrational.

## Verification & Kernel Integrity

- **Zero `sorry`s, zero external axioms, zero `native_decide`**, and no `admit`, `unsafe`, `unsafeCast`, `@[implemented_by]`, `@[extern]`, `partial`, `skipKernelTC`, or `local instance` outside `comparator/Challenge.lean`.
- **Standard axioms only**: Both `unified_dilog_linear_independent` and `log2_pi2_corollary` depend strictly on `[propext, Classical.choice, Quot.sound]`, verified by [`LinearIndependenceLog2Pi2/AuditAxioms.lean`](LinearIndependenceLog2Pi2/AuditAxioms.lean) and accepted by `lake comparator`.
- **Self-contained analytic & number-theoretic foundations**: Includes axiom-free formal proofs of the Prime Number Theorem (Chebyshev's $\psi$ and $\theta$), Saff–Totik Theorem I.1.8, Heine's determinant identity, rectangle residue calculus, Niven's irrationality of $e^a$ ($a \in \mathbb{Z} \setminus \{0\}$), and outward-rounded fixed-point integer interval arithmetic (scale $10^9$) verified by kernel reduction (`Eq.refl true` / `decide`).

## Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md) — Dependency-ordered correspondence between manuscript sections/results and Lean 4 modules/declarations.
- [`PROGRESS.md`](PROGRESS.md) — Completion status and verification gate ledger.
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md) — External axiom audit (none used).
- [`ATTRIBUTION.md`](ATTRIBUTION.md) — Authorship, AI assistance disclosure, and software acknowledgments.
- [`CITATION.cff`](CITATION.cff) — Machine-readable citation metadata.

## Building & Verifying Locally

```bash
# 1. Verify statement lock checksums
sha256sum -c statement_lock.sha256

# 2. Fetch Mathlib cache and build the library and comparator solution
lake exe cache get
lake build LinearIndependenceLog2Pi2 Solution

# 3. Verify standard axioms and non-vacuous instantiations
lake env lean LinearIndependenceLog2Pi2/AuditAxioms.lean
lake env lean LinearIndependenceLog2Pi2/SanityChecks.lean

# 4. Run external kernel verification via comparator
lake comparator --inadvisably-no-sandbox
```

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
