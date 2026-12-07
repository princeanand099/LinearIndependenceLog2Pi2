import LinearIndependenceLog2Pi2.MainTheorem

namespace LinearIndependenceLog2Pi2.SanityChecks

/-- Non-vacuous check: `unified_dilog_linear_independent` instantiates cleanly at `z = 3`. -/
example : LinearIndependent ℚ
    (![(1 : ℝ), Real.log (1 - 1 / (3 : ℝ)), dilog (1 / (3 : ℝ))] : Fin 3 → ℝ) :=
  unified_dilog_linear_independent 3 (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuous check: `unified_dilog_linear_independent` instantiates cleanly at `z = -2`. -/
example : LinearIndependent ℚ
    (![(1 : ℝ), Real.log (1 - 1 / ((-2 : ℤ) : ℝ)), dilog (1 / ((-2 : ℤ) : ℝ))] : Fin 3 → ℝ) :=
  unified_dilog_linear_independent (-2) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuous check: `log2_pi2_corollary` gives irrationality of `π^2 / log 2` and `log 2 + π^2`. -/
example : Irrational (Real.pi ^ 2 / Real.log 2) ∧ Irrational (Real.log 2 + Real.pi ^ 2) :=
  ⟨log2_pi2_corollary.2.1, log2_pi2_corollary.2.2⟩

end LinearIndependenceLog2Pi2.SanityChecks
