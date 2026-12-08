# External Axioms

`LinearIndependenceLog2Pi2` introduces no custom axioms. Every declaration depends only on Lean 4's standard axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

Verify locally with:

```bash
lake env lean LinearIndependenceLog2Pi2/AuditAxioms.lean
lake comparator
```
