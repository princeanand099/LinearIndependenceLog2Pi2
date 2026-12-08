# External Axioms

**None.**

This formalization introduces **zero** custom `axiom` declarations, **zero** external literature hypotheses, **zero** `sorry`s, and **zero** `native_decide` proofs outside `comparator/Challenge.lean`.

Running `lake env lean LinearIndependenceLog2Pi2/AuditAxioms.lean` outputs:

```text
'LinearIndependenceLog2Pi2.unified_dilog_linear_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinearIndependenceLog2Pi2.log2_pi2_corollary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All classical analytic and number-theoretic prerequisites used in the proof—including the Prime Number Theorem, Saff–Totik Theorem I.1.8, Heine's determinant identity, rectangle residue calculus, Niven's irrationality of $e^a$, and fixed-point integer interval arithmetic—are proved directly on top of Mathlib `v4.35.0`.
