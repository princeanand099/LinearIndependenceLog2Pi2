import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Instances.Real.Lemmas

namespace LinearIndependenceLog2Pi2

/-- The classical dilogarithm defined by its power series
$\mathrm{Li}_2(w) := \sum_{k=1}^{\infty} \frac{w^k}{k^2}$ for $w \in \mathbb{R}$. -/
noncomputable def dilog (w : ℝ) : ℝ :=
  ∑' n : ℕ, w ^ (n + 1) / ((n : ℝ) + 1) ^ 2

end LinearIndependenceLog2Pi2
