import ChallengeDefs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Real.Irrational

namespace LinearIndependenceLog2Pi2

/-- Theorem 1.1: For every integer $z \in \mathbb{Z} \setminus \{0, 1, 2\}$, the three real numbers
$1$, $\log(1 - 1/z)$, and $\mathrm{Li}_2(1/z)$ are linearly independent over $\mathbb{Q}$. -/
theorem unified_dilog_linear_independent (z : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2) :
    LinearIndependent ℚ
      (![(1 : ℝ), Real.log (1 - 1 / (z : ℝ)), dilog (1 / (z : ℝ))] : Fin 3 → ℝ) := by
  sorry

/-- Corollary 1.2: The three real numbers $1$, $\log 2$, and $\pi^2$ are linearly independent
over $\mathbb{Q}$; in particular, $\pi^2 / \log 2$ and $\log 2 + \pi^2$ are irrational. -/
theorem log2_pi2_corollary :
    LinearIndependent ℚ (![(1 : ℝ), Real.log 2, Real.pi ^ 2] : Fin 3 → ℝ) ∧
    Irrational (Real.pi ^ 2 / Real.log 2) ∧
    Irrational (Real.log 2 + Real.pi ^ 2) := by
  sorry

end LinearIndependenceLog2Pi2
