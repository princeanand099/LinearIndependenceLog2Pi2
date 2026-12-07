import LinearIndependenceLog2Pi2.ContourRepresentation
import LinearIndependenceLog2Pi2.LogPotentialCore
import LinearIndependenceLog2Pi2.SaffTotikAndHeine
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Section 6 (Part A): Stirling Bounds, Lemma 6.1, and Discrete Frostman Inequality

This file establishes:
1. Elementary factorial bounds (`log_factorial_le`, `log_factorial_ge`) and the Hankel
   normalization asymptotic (`log_hankel_scaling_le`) for odd `q ≥ 3` (`A = 4q`, `B = (q-1)/2`, `C = (5q+1)/2`).
2. **Lemma 6.1** (`log_norm_RqC_le`): uniform upper bound
   `Real.log ‖RqC q t‖ ≤ (paramA q : ℝ) * VR (t / (paramA q : ℂ)) + 10 * Real.log (paramA q : ℝ) + 10`
   for all odd `q ≥ 3` and `x0 q ≤ t.re`, plus the imaginary-shift bound (`norm_RqC_imag_shift_le`)
   and real-shift bound on `VR` (`VR_add_real_le`).
3. **Discrete Frostman / Saff–Totik Inequality** (`discrete_frostman_bound`): for any
   atomless compactly supported probability measure `ν` with log-Lipschitz potential,
   the Vandermonde product `∏_{i < j} ‖u_j - u_i‖^2` is bounded pointwise by the
   product of `exp(2 C U^ν(u_i))` times `exp(-C^2 I(ν) + o(C^2))`.
-/

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Complex MeasureTheory Set Filter Topology Real

/-! ### Part 1: Elementary Factorial & Hankel Scaling Bounds -/

private lemma integral_log_Icc (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x = (b * Real.log b - b) - (a * Real.log a - a) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => t * Real.log t - t) (Real.log x) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have h1 := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
    have h2 := h1.sub (hasDerivAt_id x)
    exact h2.congr_deriv (by simp [mul_inv_cancel₀ hx0])
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le ha hx.1)

/-- Elementary Stirling lower bound: for `n ≥ 1`, `n log n - n + 1 ≤ log (n!)`. -/
lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 ≤ Real.log (n.factorial : ℝ) := by
  have hsum_fac : Real.log (n.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
          ih hm1, Finset.sum_Icc_succ_top (by omega)]
        ring
  rw [hsum_fac]
  have hint : ∫ x in (1 : ℝ)..(n : ℝ), Real.log x = (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
    rw [integral_log_Icc 1 (n : ℝ) zero_lt_one (by exact_mod_cast hn)]
    simp
  rw [← hint]
  have hsplit : ∀ m : ℕ, 1 ≤ m →
      ∫ x in (1 : ℝ)..(m : ℝ), Real.log x ≤ ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr; simp
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
        have hint1 : IntervalIntegrable Real.log volume (1 : ℝ) (r : ℝ) :=
          (Real.continuousOn_log.mono fun x hx => by
            rw [uIcc_of_le (by exact_mod_cast hr1)] at hx; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)).intervalIntegrable
        have hint2 : IntervalIntegrable Real.log volume (r : ℝ) ((r + 1 : ℕ) : ℝ) :=
          (Real.continuousOn_log.mono fun x hx => by
            rw [uIcc_of_le (by exact_mod_cast Nat.le_succ r)] at hx
            exact ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hr1 : (0 : ℝ) < (r : ℝ)) hx.1)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
          Finset.sum_Icc_succ_top (by omega)]
        refine add_le_add (ih hr1) ?_
        have hbd : ∫ x in (r : ℝ)..((r + 1 : ℕ) : ℝ), Real.log x ≤
            ∫ _ in (r : ℝ)..((r + 1 : ℕ) : ℝ), Real.log ((r + 1 : ℕ) : ℝ) := by
          refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ r) hint2 intervalIntegrable_const ?_
          intro x hx
          exact Real.log_le_log (lt_of_lt_of_le (by exact_mod_cast hr1 : (0 : ℝ) < (r : ℝ)) hx.1) hx.2
        rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
        push_cast at hbd ⊢; linarith
  exact hsplit n hn

/-- Elementary Stirling upper bound: for `n ≥ 1`, `log (n!) ≤ (n + 1) log (n + 1) - n`. -/
lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) := by
  have hsum_fac : Real.log (n.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
          ih hm1, Finset.sum_Icc_succ_top (by omega)]
        ring
  rw [hsum_fac]
  have hint : ∫ x in (1 : ℝ)..((n : ℝ) + 1), Real.log x = ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) - (n : ℝ) := by
    rw [integral_log_Icc 1 ((n : ℝ) + 1) zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    simp; ring
  rw [← hint]
  have hsplit : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.Icc 1 m, Real.log (k : ℝ) ≤ ∫ x in (1 : ℝ)..((m : ℝ) + 1), Real.log x := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr
        simp only [Nat.cast_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one]
        have hnn : (0 : ℝ) ≤ ∫ x in (1 : ℝ)..(2 : ℝ), Real.log x :=
          intervalIntegral.integral_nonneg (by norm_num) fun x hx => Real.log_nonneg hx.1
        have h2 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h2]; exact hnn
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
        have hint1 : IntervalIntegrable Real.log volume (1 : ℝ) ((r : ℝ) + 1) :=
          (Real.continuousOn_log.mono fun x hx => by
            rw [uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) r])] at hx
            exact ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)).intervalIntegrable
        have hint2 : IntervalIntegrable Real.log volume ((r : ℝ) + 1) (((r + 1 : ℕ) : ℝ) + 1) :=
          (Real.continuousOn_log.mono fun x hx => by
            rw [uIcc_of_le (by push_cast; linarith)] at hx
            exact ne_of_gt (lt_of_lt_of_le (by positivity : (0 : ℝ) < (r : ℝ) + 1) hx.1)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
          Finset.sum_Icc_succ_top (by omega)]
        refine add_le_add (ih hr1) ?_
        have hbd : ∫ _ in ((r : ℝ) + 1)..(((r + 1 : ℕ) : ℝ) + 1), Real.log ((r + 1 : ℕ) : ℝ) ≤
            ∫ x in ((r : ℝ) + 1)..(((r + 1 : ℕ) : ℝ) + 1), Real.log x := by
          refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const hint2 ?_
          intro x hx
          exact Real.log_le_log (by positivity) (by push_cast at hx ⊢; linarith [hx.1])
        rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
        push_cast at hbd ⊢; linarith
  exact hsplit n hn

/-- Lower bound for `∑_{i=1}^{C-1} (i log i - i)`:
`≥ (1/2) C^2 log C - (3/4) C^2 - C log C - C` for `C ≥ 2`. -/
lemma sum_i_log_i_ge (C : ℕ) (hC : 2 ≤ C) :
    (1 / 2 : ℝ) * (C : ℝ) ^ 2 * Real.log (C : ℝ) - (3 / 4 : ℝ) * (C : ℝ) ^ 2 -
      (C : ℝ) * Real.log (C : ℝ) - (C : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (C - 1), ((i : ℝ) * Real.log (i : ℝ) - (i : ℝ)) := by
  have h1 : ∀ k : ℕ, 1 ≤ k →
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x * Real.log x - x) ≤
        ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
    intro k hk
    have hcont : ContinuousOn (fun x : ℝ => x * Real.log x - x) (uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      rw [uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
      refine (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx => ?_)).sub continuousOn_id
      exact ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ)) hx.1)
    have hle : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (x * Real.log x - x) ≤
        ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ)) := by
      refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k) hcont.intervalIntegrable
        intervalIntegrable_const fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ)) hx.1
      have hlog : Real.log x ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hx_pos hx.2
      have hnn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + 1 by omega))
      nlinarith [hx.1, hx.2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    push_cast at hle ⊢; linarith
  have hint_tot : ∫ x in (1 : ℝ)..(C : ℝ), (x * Real.log x - x) =
      (1 / 2 : ℝ) * (C : ℝ) ^ 2 * Real.log (C : ℝ) - (3 / 4 : ℝ) * (C : ℝ) ^ 2 + 3 / 4 := by
    have hd : ∀ x ∈ uIcc (1 : ℝ) (C : ℝ),
        HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 * Real.log t - (3 / 4 : ℝ) * t ^ 2) (x * Real.log x - x) x := by
      intro x hx
      rw [uIcc_of_le (by exact_mod_cast (show 1 ≤ C by omega))] at hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
      have h1 := (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).mul (Real.hasDerivAt_log hx0)).sub
        ((hasDerivAt_pow 2 x).const_mul (3 / 4 : ℝ))
      convert h1 using 1; field_simp [hx0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_]
    · simp
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by exact_mod_cast (show 1 ≤ C by omega))]
      exact (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx =>
        ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))).sub continuousOn_id
  have hsum_int : ∀ m : ℕ, 1 ≤ m →
      ∫ x in (1 : ℝ)..(m : ℝ), (x * Real.log x - x) ≤
        ∑ k ∈ Finset.Icc 1 (m - 1), (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      by_cases hr : r = 0
      · subst hr; simp
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
        have hint1 : IntervalIntegrable (fun x : ℝ => x * Real.log x - x) volume (1 : ℝ) (r : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (by exact_mod_cast hr1)]
          exact (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx =>
            ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))).sub continuousOn_id
        have hint2 : IntervalIntegrable (fun x : ℝ => x * Real.log x - x) volume (r : ℝ) ((r + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (by exact_mod_cast Nat.le_succ r)]
          exact (continuousOn_id.mul (Real.continuousOn_log.mono fun x hx =>
            ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hr1 : (0 : ℝ) < (r : ℝ)) hx.1))).sub continuousOn_id
        rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have hIcc : Finset.Icc 1 (r + 1 - 1) = insert r (Finset.Icc 1 (r - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp; omega)]
        linarith [ih hr1, h1 r hr1]
  have hstep := hsum_int C (by omega)
  rw [hint_tot] at hstep
  have hshift : ∑ k ∈ Finset.Icc 1 (C - 1), (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ)) =
      (∑ i ∈ Finset.Icc 1 (C - 1), ((i : ℝ) * Real.log (i : ℝ) - (i : ℝ))) +
        (C : ℝ) * Real.log (C : ℝ) := by
    have hsplit_s : ∑ k ∈ Finset.Icc 1 (C - 1), (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ)) =
        (∑ k ∈ Finset.Icc 1 (C - 1), ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) -
          ∑ k ∈ Finset.Icc 1 (C - 1), (k : ℝ) := Finset.sum_sub_distrib _ _
    have hsplit_r : ∑ i ∈ Finset.Icc 1 (C - 1), ((i : ℝ) * Real.log (i : ℝ) - (i : ℝ)) =
        (∑ i ∈ Finset.Icc 1 (C - 1), (i : ℝ) * Real.log (i : ℝ)) -
          ∑ i ∈ Finset.Icc 1 (C - 1), (i : ℝ) := Finset.sum_sub_distrib _ _
    have hbij : ∑ k ∈ Finset.Icc 1 (C - 1), ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 2 C, (j : ℝ) * Real.log (j : ℝ) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    have h2C : ∑ j ∈ Finset.Icc 2 C, (j : ℝ) * Real.log (j : ℝ) =
        (∑ j ∈ Finset.Icc 1 (C - 1), (j : ℝ) * Real.log (j : ℝ)) + (C : ℝ) * Real.log (C : ℝ) := by
      have hI1 : Finset.Icc 1 C = insert 1 (Finset.Icc 2 C) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 1 C = insert C (Finset.Icc 1 (C - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hs1 : ∑ j ∈ Finset.Icc 1 C, (j : ℝ) * Real.log (j : ℝ) =
          ∑ j ∈ Finset.Icc 2 C, (j : ℝ) * Real.log (j : ℝ) := by
        rw [hI1, Finset.sum_insert (by simp)]; simp
      have hs2 : ∑ j ∈ Finset.Icc 1 C, (j : ℝ) * Real.log (j : ℝ) =
          (C : ℝ) * Real.log (C : ℝ) + ∑ j ∈ Finset.Icc 1 (C - 1), (j : ℝ) * Real.log (j : ℝ) := by
        rw [hI2, Finset.sum_insert (by simp; omega)]
      linarith
    rw [hsplit_s, hsplit_r, hbij, h2C]; ring
  linarith [Nat.cast_nonneg (α := ℝ) C]

/-- Exact asymptotic upper bound for the Hankel scaling & normalization factor for odd `q ≥ Q₀`:
`log (A^{C(C-1)} / (C! * hankelNormProd q)) ≤ A^2 * ((5/8)^2 * (3/2 - log (5/8)) + ε)`. -/
lemma log_hankel_scaling_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Odd q → Q₀ ≤ q →
      Real.log (((paramA q : ℝ) ^ (paramC q * (paramC q - 1))) /
        (((paramC q).factorial : ℝ) * (hankelNormProd q : ℝ))) ≤
        (paramA q : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8)) + ε) := by
  -- For odd `q ≥ 3`: `A = 4 q`, `C = (5 q + 1) / 2 = (5/8) A + 1/2`.
  -- `log(A/C) = -log(5/8 + 1/(8q)) ≤ -log(5/8)`.
  -- Error term is `≤ (10 q * log(4 q) + 40 q) / (16 q^2) → 0`.
  have htend : Tendsto (fun q : ℕ => ((10 * (q : ℝ)) * Real.log (4 * (q : ℝ)) + 40 * (q : ℝ)) / (16 * (q : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using h
    have h2 : Tendsto (fun q : ℕ => Real.log (4 * (q : ℝ)) / (4 * (q : ℝ))) atTop (𝓝 0) :=
      h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h3 : Tendsto (fun q : ℕ => (40 / 16 : ℝ) * (Real.log (4 * (q : ℝ)) / (4 * (q : ℝ))) +
        (40 / 16 : ℝ) * ((q : ℝ)⁻¹)) atTop (𝓝 ((40 / 16 : ℝ) * 0 + (40 / 16 : ℝ) * 0)) :=
      (h2.const_mul _).add ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _)
    simp only [mul_zero, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [ne_of_gt hqr]; ring
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  refine ⟨max 3 Q₀, fun q hodd hq => ?_⟩
  have hq3 : 3 ≤ q := le_trans (le_max_left _ _) hq
  have hqQ : Q₀ ≤ q := le_trans (le_max_right _ _) hq
  obtain ⟨m, hm⟩ := hodd
  have hA : (paramA q : ℝ) = 4 * (q : ℝ) := by unfold paramA; push_cast; ring
  have hC : (paramC q : ℝ) = (5 / 8 : ℝ) * (paramA q : ℝ) + 1 / 2 := by
    have hC_nat : 2 * paramC q = 5 * q + 1 := by unfold paramC; omega
    have hC_r : (2 : ℝ) * (paramC q : ℝ) = 5 * (q : ℝ) + 1 := by exact_mod_cast hC_nat
    rw [hA]; linarith
  have hC2 : 2 ≤ paramC q := by unfold paramC; omega
  have hA_pos : (0 : ℝ) < (paramA q : ℝ) := by rw [hA]; positivity
  have hC_pos : (0 : ℝ) < (paramC q : ℝ) := by rw [hC]; positivity
  have hfacC_pos : (0 : ℝ) < ((paramC q).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnorm_pos : (0 : ℝ) < (hankelNormProd q : ℝ) := by
    unfold hankelNormProd; push_cast
    exact Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos i)) 2
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (ne_of_gt hfacC_pos) (ne_of_gt hnorm_pos)]
  have hlog_norm : Real.log (hankelNormProd q : ℝ) =
      2 * ∑ i ∈ Finset.Icc 1 (paramC q - 1), Real.log (i.factorial : ℝ) := by
    unfold hankelNormProd; push_cast
    rw [Real.log_prod fun i _ => ne_of_gt (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos i)) 2)]
    simp only [Real.log_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    congr 1
    have hsplit : Finset.range (paramC q) = insert 0 (Finset.Icc 1 (paramC q - 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hlog_norm]
  have hsum_ge : (1 / 2 : ℝ) * (paramC q : ℝ) ^ 2 * Real.log (paramC q : ℝ) -
      (3 / 4 : ℝ) * (paramC q : ℝ) ^ 2 - (paramC q : ℝ) * Real.log (paramC q : ℝ) - (paramC q : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 (paramC q - 1), Real.log (i.factorial : ℝ) := by
    refine le_trans (sum_i_log_i_ge (paramC q) hC2) (Finset.sum_le_sum fun i hi => ?_)
    linarith [log_factorial_ge i (Finset.mem_Icc.mp hi).1]
  have hfacC_ge := log_factorial_ge (paramC q) (by omega)
  have hCC1 : ((paramC q * (paramC q - 1) : ℕ) : ℝ) ≤ (paramC q : ℝ) ^ 2 := by
    have h1 : paramC q * (paramC q - 1) ≤ paramC q * paramC q := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [sq, ← Nat.cast_mul]; exact_mod_cast h1
  have hlogA_nn : 0 ≤ Real.log (paramA q : ℝ) := Real.log_nonneg (by rw [hA]; linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3])
  have hpow_le : ((paramC q * (paramC q - 1) : ℕ) : ℝ) * Real.log (paramA q : ℝ) ≤
      (paramC q : ℝ) ^ 2 * Real.log (paramA q : ℝ) :=
    mul_le_mul_of_nonneg_right hCC1 hlogA_nn
  have hlog_ratio : Real.log (paramA q : ℝ) - Real.log (paramC q : ℝ) ≤ -Real.log (5 / 8 : ℝ) := by
    rw [← Real.log_div (ne_of_gt hA_pos) (ne_of_gt hC_pos), ← Real.log_inv]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hC_pos, hC]; have h58 : (5 / 8 : ℝ)⁻¹ = 8 / 5 := by norm_num
    rw [h58]; linarith
  have hC_le_A : (paramC q : ℝ) ≤ (paramA q : ℝ) := by
    rw [hC, hA]; linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3]
  have hlogC_le : Real.log (paramC q : ℝ) ≤ Real.log (paramA q : ℝ) := Real.log_le_log hC_pos hC_le_A
  have hC_le_3q : (paramC q : ℝ) ≤ 3 * (q : ℝ) := by
    rw [hC, hA]; linarith [show (3 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq3]
  have hconst_pos : (0 : ℝ) ≤ 3 / 2 - Real.log (5 / 8 : ℝ) := by
    have : Real.log (5 / 8 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    linarith
  have hC2_diff : (paramC q : ℝ) ^ 2 = (5 / 8 : ℝ) ^ 2 * (paramA q : ℝ) ^ 2 + (5 / 8 : ℝ) * (paramA q : ℝ) + 1 / 4 := by
    rw [hC]; ring
  have hlog58 : -Real.log (5 / 8 : ℝ) ≤ 1 := by
    rw [← Real.log_inv]; have : (5 / 8 : ℝ)⁻¹ = 8 / 5 := by norm_num
    rw [this]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 5)]
  have herr := le_of_lt (hQ₀ q hqQ)
  have herr' : (10 * (q : ℝ)) * Real.log (4 * (q : ℝ)) + 40 * (q : ℝ) ≤ (16 * (q : ℝ) ^ 2) * ε := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (q : ℝ) ^ 2)).mp herr
    linarith
  have hA_sq : (paramA q : ℝ) ^ 2 = 16 * (q : ℝ) ^ 2 := by rw [hA]; ring
  have hq3_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hstep1 : (paramC q : ℝ) ^ 2 * Real.log (paramA q : ℝ) -
      ((paramC q : ℝ) * Real.log (paramC q : ℝ) - (paramC q : ℝ) + 1) -
      2 * ((1 / 2 : ℝ) * (paramC q : ℝ) ^ 2 * Real.log (paramC q : ℝ) -
        (3 / 4 : ℝ) * (paramC q : ℝ) ^ 2 - (paramC q : ℝ) * Real.log (paramC q : ℝ) - (paramC q : ℝ)) =
      (paramC q : ℝ) ^ 2 * (3 / 2 + (Real.log (paramA q : ℝ) - Real.log (paramC q : ℝ))) +
        ((paramC q : ℝ) * Real.log (paramC q : ℝ) + 3 * (paramC q : ℝ)) - 1 := by ring
  have hstep2 : (paramC q : ℝ) ^ 2 * (3 / 2 + (Real.log (paramA q : ℝ) - Real.log (paramC q : ℝ))) ≤
      (paramC q : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8 : ℝ)) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have hstep3 : ((5 / 8 : ℝ) * (paramA q : ℝ) + 1 / 4) * (3 / 2 - Real.log (5 / 8 : ℝ)) ≤ 10 * (q : ℝ) := by
    rw [hA]; nlinarith
  have hstep4 : (paramC q : ℝ) * Real.log (paramC q : ℝ) + 3 * (paramC q : ℝ) ≤
      10 * (q : ℝ) * Real.log (4 * (q : ℝ)) + 30 * (q : ℝ) := by
    rw [← hA]; nlinarith [hlogA_nn, hlogC_le, hC_le_3q]
  have hstep2' : (paramC q : ℝ) ^ 2 * (3 / 2 + (Real.log (paramA q : ℝ) - Real.log (paramC q : ℝ))) ≤
      (5 / 8 : ℝ) ^ 2 * (paramA q : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8 : ℝ)) + 10 * (q : ℝ) := by
    have hsplit_c : (paramC q : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8 : ℝ)) =
        (5 / 8 : ℝ) ^ 2 * (paramA q : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8 : ℝ)) +
        ((5 / 8 : ℝ) * (paramA q : ℝ) + 1 / 4) * (3 / 2 - Real.log (5 / 8 : ℝ)) := by
      rw [hC2_diff]; ring
    linarith [hstep2, hstep3, hsplit_c]
  have hcomb_all : (paramC q : ℝ) ^ 2 * Real.log (paramA q : ℝ) -
      ((paramC q : ℝ) * Real.log (paramC q : ℝ) - (paramC q : ℝ) + 1) -
      2 * ((1 / 2 : ℝ) * (paramC q : ℝ) ^ 2 * Real.log (paramC q : ℝ) -
        (3 / 4 : ℝ) * (paramC q : ℝ) ^ 2 - (paramC q : ℝ) * Real.log (paramC q : ℝ) - (paramC q : ℝ)) ≤
      (paramA q : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8 : ℝ)) + ε) := by
    have hA_eps : (16 * (q : ℝ) ^ 2) * ε = (paramA q : ℝ) ^ 2 * ε := by rw [hA_sq]
    have hfac_eq : (5 / 8 : ℝ) ^ 2 * (paramA q : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8 : ℝ)) + (paramA q : ℝ) ^ 2 * ε =
        (paramA q : ℝ) ^ 2 * ((5 / 8 : ℝ) ^ 2 * (3 / 2 - Real.log (5 / 8 : ℝ)) + ε) := by ring
    linarith [hstep1, hstep2', hstep4, herr', hA_eps, hfac_eq]
  linarith [hpow_le, hfacC_ge, hsum_ge, hcomb_all]

/-! ### Part 2: Lemma 6.1 — Uniform Upper Bound on `‖RqC q t‖` -/

private lemma integral_log_norm_sub {u : ℂ} {a : ℝ} (ha : 0 < a) (hre : a < u.re) :
    ∫ s in (0 : ℝ)..a, Real.log ‖u - (s : ℂ)‖ =
      (u * Complex.log u - (u - (a : ℂ)) * Complex.log (u - (a : ℂ))).re - a := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun x : ℝ => -((u - (x : ℂ)) * Complex.log (u - (x : ℂ)) - (u - (x : ℂ))).re)
        (Real.log ‖u - (s : ℂ)‖) s := by
    intro s hs
    rw [uIcc_of_le (le_of_lt ha)] at hs
    have hpos : 0 < (u - (s : ℂ)).re := by simp; linarith [hs.2]
    have hslit : u - (s : ℂ) ∈ Complex.slitPlane := Or.inl hpos
    have h1 : HasDerivAt (fun x : ℝ => u - (x : ℂ)) (-1 : ℂ) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_sub u
    have hlog : HasDerivAt (fun x : ℝ => Complex.log (u - (x : ℂ))) ((-1 : ℂ) / (u - (s : ℂ))) s := by
      have := (Complex.hasDerivAt_log hslit).scomp s h1
      simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using this
    have hprod := h1.mul hlog
    have hdiff := (hprod.sub h1).neg
    have hne : u - (s : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hval : -((-1 : ℂ) * Complex.log (u - (s : ℂ)) + (u - (s : ℂ)) * ((-1 : ℂ) / (u - (s : ℂ))) - (-1 : ℂ)) =
        Complex.log (u - (s : ℂ)) := by
      field_simp [hne]; ring
    rw [hval] at hdiff
    have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdiff
    simpa [Function.comp_def, Complex.log_re] using hre_d
  have hcont : ContinuousOn (fun s : ℝ => Real.log ‖u - (s : ℂ)‖) (uIcc 0 a) := by
    rw [uIcc_of_le (le_of_lt ha)]
    refine ContinuousOn.comp Real.continuousOn_log (by fun_prop : Continuous (fun s : ℝ => ‖u - (s : ℂ)‖)).continuousOn ?_
    intro s hs
    have hpos : 0 < (u - (s : ℂ)).re := by simp; linarith [hs.2]
    exact ne_of_gt (norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hpos; linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [Complex.ofReal_zero, sub_zero, sub_re, ofReal_re]
  ring

private lemma integral_log_norm_add {u : ℂ} (hre : 0 < u.re) :
    ∫ s in (0 : ℝ)..(1 : ℝ), Real.log ‖u + (s : ℂ)‖ =
      ((u + 1) * Complex.log (u + 1) - u * Complex.log u).re - 1 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => ((u + (x : ℂ)) * Complex.log (u + (x : ℂ)) - (u + (x : ℂ))).re)
        (Real.log ‖u + (s : ℂ)‖) s := by
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    have hpos : 0 < (u + (s : ℂ)).re := by simp; linarith [hs.1]
    have hslit : u + (s : ℂ) ∈ Complex.slitPlane := Or.inl hpos
    have h1 : HasDerivAt (fun x : ℝ => u + (x : ℂ)) (1 : ℂ) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_add u
    have hlog : HasDerivAt (fun x : ℝ => Complex.log (u + (x : ℂ))) ((1 : ℂ) / (u + (s : ℂ))) s := by
      have := (Complex.hasDerivAt_log hslit).scomp s h1
      simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using this
    have hprod := h1.mul hlog
    have hdiff := hprod.sub h1
    have hne : u + (s : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hval : (1 : ℂ) * Complex.log (u + (s : ℂ)) + (u + (s : ℂ)) * ((1 : ℂ) / (u + (s : ℂ))) - 1 =
        Complex.log (u + (s : ℂ)) := by
      field_simp [hne]; ring
    rw [hval] at hdiff
    have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdiff
    simpa [Function.comp_def, Complex.log_re] using hre_d
  have hcont : ContinuousOn (fun s : ℝ => Real.log ‖u + (s : ℂ)‖) (uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num)]
    refine ContinuousOn.comp Real.continuousOn_log (by fun_prop : Continuous (fun s : ℝ => ‖u + (s : ℂ)‖)).continuousOn ?_
    intro s hs
    have hpos : 0 < (u + (s : ℂ)).re := by simp; linarith [hs.1]
    exact ne_of_gt (norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hpos; linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, add_zero, sub_re, add_re, one_re]
  ring

private lemma norm_RqC_eq (q : ℕ) (t : ℂ) :
    ‖RqC q t‖ =
      (((paramA q).factorial : ℝ) / (((paramB q).factorial : ℝ) ^ 2)) *
        (∏ j ∈ Finset.range (paramB q), ‖t + ((-(paramB q : ℚ) + (j : ℚ) : ℚ) : ℂ)‖) ^ 2 /
        ∏ j ∈ Finset.range (paramA q + 1), ‖t + ((j : ℚ) : ℂ)‖ := by
  unfold RqC RqScale RqNumPoly RqDenPoly
  rw [norm_div, norm_mul, Complex.norm_ratCast]
  have h1 : ‖evalC (pochPoly (-(paramB q : ℚ)) (paramB q) ^ 2) t‖ =
      (∏ j ∈ Finset.range (paramB q), ‖t + ((-(paramB q : ℚ) + (j : ℚ) : ℚ) : ℂ)‖) ^ 2 := by
    rw [evalC_pow, evalC_pochPoly, norm_pow, norm_prod]
    congr 1; refine Finset.prod_congr rfl fun j _ => by push_cast; ring_nf
  have h2 : ‖evalC (pochPoly 0 (paramA q + 1)) t‖ =
      ∏ j ∈ Finset.range (paramA q + 1), ‖t + ((j : ℚ) : ℂ)‖ := by
    rw [evalC_pochPoly, norm_prod]
    refine Finset.prod_congr rfl fun j _ => by simp
  rw [h1, h2]
  have hpos : (0 : ℝ) < ((paramA q).factorial : ℝ) / (((paramB q).factorial : ℝ) ^ 2) := by positivity
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, abs_of_pos hpos]

/-- Uniform real-shift upper bound on `VR`: for `1/8 ≤ v.re` and `0 < δ ≤ 1/8`,
`VR (v + δ) - VR v ≤ 2 * δ * (Real.log (2 / δ) + 1)`. -/
lemma VR_add_real_le {v : ℂ} (hv : (1 / 8 : ℝ) ≤ v.re) {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    VR (v + (δ : ℂ)) - VR v ≤ 2 * δ * (Real.log (2 / δ) + 1) := by
  have hstep : ∀ ε : ℝ, 0 < ε → ε < δ →
      VR (v + (δ : ℂ)) - VR (v + (ε : ℂ)) ≤
        2 * δ * (Real.log (2 / δ) + 1) - 2 * ε * (Real.log (2 / ε) + 1) := by
    intro ε hε0 hεδ
    have hd : ∀ t ∈ uIcc ε δ,
        HasDerivAt (fun x : ℝ => VR (v + (x : ℂ)))
          (3 * Real.log ‖v + (t : ℂ)‖ - 2 * Real.log ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ -
            Real.log ‖v + (t : ℂ) + 1‖) t := by
      intro t ht
      rw [uIcc_of_le (le_of_lt hεδ)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
      have hterm : ∀ c : ℝ, 0 < (v + (t : ℂ) + (c : ℂ)).re →
          HasDerivAt (fun x : ℝ => ((v + (x : ℂ) + (c : ℂ)) * Complex.log (v + (x : ℂ) + (c : ℂ))).re)
            (Real.log ‖v + (t : ℂ) + (c : ℂ)‖ + 1) t := by
        intro c hc
        have hslit : v + (t : ℂ) + (c : ℂ) ∈ Complex.slitPlane := Or.inl hc
        have h1 : HasDerivAt (fun x : ℝ => v + (x : ℂ) + (c : ℂ)) (1 : ℂ) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_add v).add_const (c : ℂ)
        have hlog : HasDerivAt (fun x : ℝ => Complex.log (v + (x : ℂ) + (c : ℂ))) ((1 : ℂ) / (v + (t : ℂ) + (c : ℂ))) t := by
          have := (Complex.hasDerivAt_log hslit).scomp t h1
          simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using this
        have hprod := h1.mul hlog
        have hne : v + (t : ℂ) + (c : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
        have hval : (1 : ℂ) * Complex.log (v + (t : ℂ) + (c : ℂ)) +
            (v + (t : ℂ) + (c : ℂ)) * ((1 : ℂ) / (v + (t : ℂ) + (c : ℂ))) =
            Complex.log (v + (t : ℂ) + (c : ℂ)) + 1 := by
          field_simp [hne]
        rw [hval] at hprod
        have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
        simpa [Function.comp_def, Complex.log_re] using hre_d
      have h0 := hterm 0 (by simp; linarith)
      have h18 := hterm (-(1 / 8)) (by simp; linarith)
      have h1 := hterm 1 (by simp; linarith)
      have hcomb := (((h0.const_mul 3).sub (h18.const_mul 2)).sub h1).add_const ((3 / 4 : ℝ) * Real.log 2)
      have hfun : (fun x : ℝ => VR (v + (x : ℂ))) = fun x : ℝ =>
          3 * ((v + (x : ℂ) + ((0 : ℝ) : ℂ)) * Complex.log (v + (x : ℂ) + ((0 : ℝ) : ℂ))).re -
          2 * ((v + (x : ℂ) + ((-(1 / 8) : ℝ) : ℂ)) * Complex.log (v + (x : ℂ) + ((-(1 / 8) : ℝ) : ℂ))).re -
          ((v + (x : ℂ) + ((1 : ℝ) : ℂ)) * Complex.log (v + (x : ℂ) + ((1 : ℝ) : ℂ))).re +
          (3 / 4 : ℝ) * Real.log 2 := by
        ext x; unfold VR
        have h18' : v + (x : ℂ) + ((-(1 / 8) : ℝ) : ℂ) = v + (x : ℂ) - 1 / 8 := by push_cast; ring
        have hlog18 : -(1 / 4 : ℝ) * Real.log (1 / 8 : ℝ) = (3 / 4 : ℝ) * Real.log 2 := by
          rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow]; push_cast; ring
        rw [hlog18]
        simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_one, h18', sub_re, mul_assoc,
          mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
        ring
      rw [hfun]
      convert hcomb using 1
      have h18' : v + (t : ℂ) + ((-(1 / 8) : ℝ) : ℂ) = v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ) := by push_cast; ring
      simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_one, h18']
      ring
    have hcont : ContinuousOn (fun t : ℝ =>
        3 * Real.log ‖v + (t : ℂ)‖ - 2 * Real.log ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ -
          Real.log ‖v + (t : ℂ) + 1‖) (uIcc ε δ) := by
      rw [uIcc_of_le (le_of_lt hεδ)]
      have hc : ∀ c : ℝ, (∀ t ∈ Icc ε δ, 0 < (v + (t : ℂ) + (c : ℂ)).re) →
          ContinuousOn (fun t : ℝ => Real.log ‖v + (t : ℂ) + (c : ℂ)‖) (Icc ε δ) := fun c hc =>
        ContinuousOn.comp Real.continuousOn_log (by fun_prop : Continuous (fun t : ℝ => ‖v + (t : ℂ) + (c : ℂ)‖)).continuousOn
          fun t ht => ne_of_gt (norm_pos_iff.mpr fun h0 => by have := hc t ht; rw [h0, zero_re] at this; linarith)
      have h0 : ContinuousOn (fun t : ℝ => Real.log ‖v + (t : ℂ)‖) (Icc ε δ) := by
        simpa using hc 0 fun t ht => by simp; linarith [ht.1]
      have h18 : ContinuousOn (fun t : ℝ => Real.log ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖) (Icc ε δ) := by
        simpa [sub_eq_add_neg] using hc (-(1 / 8)) fun t ht => by simp; linarith [ht.1]
      have h1 : ContinuousOn (fun t : ℝ => Real.log ‖v + (t : ℂ) + 1‖) (Icc ε δ) := by
        simpa using hc 1 fun t ht => by simp; linarith [ht.1]
      exact ((continuousOn_const.mul h0).sub (continuousOn_const.mul h18)).sub h1
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    have hcont2 : ContinuousOn (fun t : ℝ => 2 * Real.log (2 / t)) (uIcc ε δ) := by
      rw [uIcc_of_le (le_of_lt hεδ)]
      refine continuousOn_const.mul (ContinuousOn.comp Real.continuousOn_log
        (continuousOn_const.div continuousOn_id fun t ht => ne_of_gt (lt_of_lt_of_le hε0 ht.1)) ?_)
      intro t ht; exact div_ne_zero (by norm_num) (ne_of_gt (lt_of_lt_of_le hε0 ht.1))
    have hrhs_int : ∫ t in ε..δ, 2 * Real.log (2 / t) =
        2 * δ * (Real.log (2 / δ) + 1) - 2 * ε * (Real.log (2 / ε) + 1) := by
      have hd2 : ∀ t ∈ uIcc ε δ,
          HasDerivAt (fun x : ℝ => 2 * x * (Real.log (2 / x) + 1)) (2 * Real.log (2 / t)) t := by
        intro t ht
        rw [uIcc_of_le (le_of_lt hεδ)] at ht
        have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hε0 ht.1)
        have h1 : HasDerivAt (fun x : ℝ => 2 / x) (-2 / t ^ 2) t :=
          ((hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_id t) ht0).congr_deriv (by simp)
        have hlog : HasDerivAt (fun x : ℝ => Real.log (2 / x)) (-1 / t) t := by
          have := (Real.hasDerivAt_log (div_ne_zero (by norm_num) ht0)).comp t h1
          exact this.congr_deriv (by field_simp [ht0])
        have hprod := ((hasDerivAt_id t).const_mul (2 : ℝ)).mul (hlog.add_const 1)
        exact hprod.congr_deriv (by simp only [id_eq]; field_simp [ht0]; ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hcont2.intervalIntegrable
    rw [← hrhs_int]
    refine intervalIntegral.integral_mono_on (le_of_lt hεδ) hcont.intervalIntegrable hcont2.intervalIntegrable ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hε0 ht.1
    have ht8 : t ≤ 1 / 8 := le_trans ht.2 hδ8
    have hre0 : 0 < (v + (t : ℂ)).re := by simp; linarith
    have hre18 : t ≤ (v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)).re := by simp; linarith
    have hn0 : 0 < ‖v + (t : ℂ)‖ := norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hre0; linarith
    have hn18 : t ≤ ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ :=
      le_trans hre18 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
    have hn18_pos : 0 < ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ := lt_of_lt_of_le ht0 hn18
    have hle1 : ‖v + (t : ℂ)‖ ≤ ‖v + (t : ℂ) + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, ofReal_re, one_re, add_im, ofReal_im, one_im, add_zero]
      nlinarith [show 0 < v.re + t by simp at hre0; linarith]
    have hlog1 : Real.log ‖v + (t : ℂ)‖ ≤ Real.log ‖v + (t : ℂ) + 1‖ := Real.log_le_log hn0 hle1
    have htri : ‖v + (t : ℂ)‖ ≤ ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ + 1 / 8 := by
      have h := norm_add_le (v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)) ((1 / 8 : ℝ) : ℂ)
      rw [sub_add_cancel] at h
      have h18n : ‖((1 / 8 : ℝ) : ℂ)‖ = 1 / 8 := by rw [Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    have hdiv : ‖v + (t : ℂ)‖ / ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ ≤ 2 / t := by
      rw [div_le_div_iff₀ hn18_pos ht0]; nlinarith
    have hlog2 : Real.log ‖v + (t : ℂ)‖ - Real.log ‖v + (t : ℂ) - ((1 / 8 : ℝ) : ℂ)‖ ≤ Real.log (2 / t) := by
      rw [← Real.log_div (ne_of_gt hn0) (ne_of_gt hn18_pos)]
      exact Real.log_le_log (by positivity) hdiv
    linarith
  have hmul_log_0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have hVR_tend : Tendsto (fun ε : ℝ => VR (v + (ε : ℂ))) (𝓝[>] 0) (𝓝 (VR v)) := by
    unfold VR
    have ht_slit : ∀ c : ℂ, c ∈ Complex.slitPlane →
        Tendsto (fun ε : ℝ => ((c + (ε : ℂ)) * Complex.log (c + (ε : ℂ))).re) (𝓝[>] 0) (𝓝 (c * Complex.log c).re) := by
      intro c hc
      have h1 : ContinuousAt (fun z : ℂ => (z * Complex.log z).re) c :=
        Complex.continuous_re.continuousAt.comp (continuousAt_id.mul (Complex.hasDerivAt_log hc).continuousAt)
      have h1' : ContinuousAt (fun z : ℂ => (z * Complex.log z).re) (c + ((0 : ℝ) : ℂ)) := by simpa using h1
      have h2 : ContinuousAt (fun ε : ℝ => c + (ε : ℂ)) 0 := by fun_prop
      have h3 := (h1'.comp (f := fun ε : ℝ => c + (ε : ℂ)) h2).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using h3
    have h0 := ht_slit v (Or.inl (by linarith))
    have h1 := ht_slit (v + 1) (Or.inl (by simp; linarith))
    have h18 : Tendsto (fun ε : ℝ => ((v + (ε : ℂ) - 1 / 8) * Complex.log (v + (ε : ℂ) - 1 / 8)).re)
        (𝓝[>] 0) (𝓝 ((v - 1 / 8) * Complex.log (v - 1 / 8)).re) := by
      by_cases hv18 : v - (1 / 8 : ℂ) = 0
      · have heq_v : v = 1 / 8 := sub_eq_zero.mp hv18
        subst heq_v
        simp only [sub_self, zero_mul, zero_re]
        refine hmul_log_0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := mem_Ioi.mp hε
        have h1 : (1 / 8 : ℂ) + (ε : ℂ) - 1 / 8 = (ε : ℂ) := by ring
        rw [h1, ← Complex.ofReal_log (le_of_lt hε0)]
        simp
      · have hslit : v - (1 / 8 : ℂ) ∈ Complex.slitPlane := by
          by_cases hre : 0 < (v - (1 / 8 : ℂ)).re
          · exact Or.inl hre
          · refine Or.inr fun him => hv18 (Complex.ext ?_ ?_)
            · have : (v - (1 / 8 : ℂ)).re = v.re - 1 / 8 := by simp
              simp; linarith
            · simpa using him
        have h := ht_slit (v - 1 / 8) hslit
        refine h.congr fun ε => ?_
        have : v - (1 / 8 : ℂ) + (ε : ℂ) = v + (ε : ℂ) - 1 / 8 := by ring
        rw [this]
    have h1' : Tendsto (fun ε : ℝ => ((v + (ε : ℂ) + 1) * Complex.log (v + (ε : ℂ) + 1)).re)
        (𝓝[>] 0) (𝓝 ((v + 1) * Complex.log (v + 1)).re) := by
      refine h1.congr fun ε => ?_
      have : v + 1 + (ε : ℂ) = v + (ε : ℂ) + 1 := by ring
      rw [this]
    have hlog18 : -(1 / 4 : ℝ) * Real.log (1 / 8 : ℝ) = (3 / 4 : ℝ) * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow]; push_cast; ring
    have hcomb := (((h0.const_mul 3).sub (h18.const_mul 2)).sub h1').add (tendsto_const_nhds (x := (3 / 4 : ℝ) * Real.log 2))
    convert hcomb using 1
    · ext ε; rw [hlog18]; simp only [sub_re, mul_assoc, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; ring
    · congr 1; rw [hlog18]; simp only [sub_re, mul_assoc, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; ring
  have hRHS_tend : Tendsto (fun ε : ℝ => 2 * δ * (Real.log (2 / δ) + 1) - 2 * ε * (Real.log (2 / ε) + 1))
      (𝓝[>] 0) (𝓝 (2 * δ * (Real.log (2 / δ) + 1))) := by
    have hlim0 : Tendsto (fun ε : ℝ => 2 * ε * (Real.log (2 / ε) + 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => 2 * (Real.log 2 + 1) * ε - 2 * (ε * Real.log ε)) (𝓝[>] 0)
          (𝓝 (2 * (Real.log 2 + 1) * 0 - 2 * 0)) :=
        (((continuous_const.mul continuous_id).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))).sub (hmul_log_0.const_mul 2)
      simp only [mul_zero, sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Real.log_div (by norm_num) (ne_of_gt (mem_Ioi.mp hε))]; ring
    simpa using tendsto_const_nhds.sub hlim0
  have hLHS_tend : Tendsto (fun ε : ℝ => VR (v + (δ : ℂ)) - VR (v + (ε : ℂ)))
      (𝓝[>] 0) (𝓝 (VR (v + (δ : ℂ)) - VR v)) :=
    tendsto_const_nhds.sub hVR_tend
  exact le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (by
    filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
    exact hstep ε hε.1 hε.2)

/-- **Lemma 6.1**: Uniform upper bound on `Real.log ‖RqC q t‖` for all odd `q ≥ 3` and `x0 q ≤ t.re`. -/
theorem log_norm_RqC_le {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) {t : ℂ} (ht : x0 q ≤ t.re) :
    Real.log ‖RqC q t‖ ≤ (paramA q : ℝ) * VR (t / (paramA q : ℂ)) + 10 * Real.log (paramA q : ℝ) + 10 := by
  set A : ℕ := paramA q
  set B : ℕ := paramB q
  have hA_eq : A = 4 * q := rfl
  have hB_nat : 2 * B = q - 1 := by unfold B paramB; obtain ⟨m, rfl⟩ := hodd; omega
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := by omega
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAB_r : (8 : ℝ) * (B : ℝ) = (A : ℝ) - 4 := by
    have h1 : 8 * B = A - 4 := by omega
    have h2 : (8 * B : ℕ) + 4 = A := by omega
    have h3 : (8 : ℝ) * (B : ℝ) + 4 = (A : ℝ) := by exact_mod_cast h2
    linarith
  have hBA_eq : (B : ℝ) / (A : ℝ) = 1 / 8 - 1 / (2 * (A : ℝ)) := by
    field_simp [ne_of_gt hA_pos]; linarith
  have hBA_lt : (B : ℝ) / (A : ℝ) < 1 / 8 := by rw [hBA_eq]; linarith [show (0 : ℝ) < 1 / (2 * (A : ℝ)) by positivity]
  set u : ℂ := t / (A : ℂ)
  have hu_re : u.re = t.re / (A : ℝ) := by unfold u; rw [← Complex.ofReal_natCast, div_ofReal_re]
  have hu_ge : (1 / 8 : ℝ) ≤ u.re := by
    rw [hu_re, le_div_iff₀ hA_pos]
    unfold x0 at ht
    linarith
  have hu_gt_BA : (B : ℝ) / (A : ℝ) < u.re := lt_of_lt_of_le hBA_lt hu_ge
  have ht_pos : (1 / 2 : ℝ) ≤ t.re := by
    unfold x0 at ht; linarith [Nat.cast_nonneg (α := ℝ) B]
  have hnum_ne : ∀ j ∈ Finset.range B, t + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ) ≠ 0 := fun j hj h0 => by
    have hre := congrArg Complex.re h0; simp at hre
    have hj_lt : (j : ℝ) < (B : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    unfold x0 at ht; linarith
  have hden_ne : ∀ j ∈ Finset.range (A + 1), t + ((j : ℚ) : ℂ) ≠ 0 := fun j _ h0 => by
    have hre := congrArg Complex.re h0; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [norm_RqC_eq]
  have hscale_pos : (0 : ℝ) < (A.factorial : ℝ) / ((B.factorial : ℝ) ^ 2) := by positivity
  have hnum_pos : (0 : ℝ) < ∏ j ∈ Finset.range B, ‖t + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ :=
    Finset.prod_pos fun j hj => norm_pos_iff.mpr (hnum_ne j hj)
  have hden_pos : (0 : ℝ) < ∏ j ∈ Finset.range (A + 1), ‖t + ((j : ℚ) : ℂ)‖ :=
    Finset.prod_pos fun j hj => norm_pos_iff.mpr (hden_ne j hj)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (ne_of_gt hscale_pos) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_prod fun j hj => ne_of_gt (norm_pos_iff.mpr (hnum_ne j hj)),
    Real.log_prod fun j hj => ne_of_gt (norm_pos_iff.mpr (hden_ne j hj))]
  -- Step 1: Numerator sum ≤ `B log A + A ∫_0^{B/A} log ‖u - s‖ ds`
  have hnum_le : ∑ j ∈ Finset.range B, Real.log ‖t + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ≤
      (B : ℝ) * Real.log (A : ℝ) + (A : ℝ) * ∫ s in (0 : ℝ)..((B : ℝ) / (A : ℝ)), Real.log ‖u - (s : ℂ)‖ := by
    have hbij : ∑ j ∈ Finset.range B, Real.log ‖t + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ =
        ∑ k ∈ Finset.Icc 1 B, Real.log ‖t - (k : ℂ)‖ := by
      refine Finset.sum_bij (fun j _ => B - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb h; simp only [Finset.mem_range] at ha hb; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨B - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; simp only [Finset.mem_range] at hj
        congr 2; rw [Nat.cast_sub (le_of_lt hj)]; push_cast; ring
    rw [hbij]
    have hscale_k : ∀ k ∈ Finset.Icc 1 B,
        Real.log ‖t - (k : ℂ)‖ = Real.log (A : ℝ) + Real.log ‖u - (((k : ℝ) / (A : ℝ)) : ℂ)‖ := by
      intro k hk
      have htk : t - (k : ℂ) = (A : ℂ) * (u - (((k : ℝ) / (A : ℝ)) : ℂ)) := by
        unfold u; have hAc : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hAc]
      have hkB : (k : ℝ) / (A : ℝ) ≤ (B : ℝ) / (A : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hk).2) (le_of_lt hA_pos)
      have hne : u - (((k : ℝ) / (A : ℝ)) : ℂ) ≠ 0 := fun h0 => by
        have hre := congrArg Complex.re h0; simp at hre; linarith
      rw [htk, norm_mul, Complex.norm_natCast, Real.log_mul (ne_of_gt hA_pos) (norm_ne_zero_iff.mpr hne)]
    rw [Finset.sum_congr rfl hscale_k, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : B + 1 - 1 = B := by omega
    rw [hcard, nsmul_eq_mul]
    refine add_le_add (le_refl _) ?_
    have hpiece : ∀ k ∈ Finset.Icc 1 B,
        Real.log ‖u - (((k : ℝ) / (A : ℝ)) : ℂ)‖ ≤
          (A : ℝ) * ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u - (s : ℂ)‖ := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkB : k ≤ B := (Finset.mem_Icc.mp hk).2
      have hle_end : ((k - 1 : ℕ) : ℝ) / (A : ℝ) ≤ (k : ℝ) / (A : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (le_of_lt hA_pos)
      have hkA_le : (k : ℝ) / (A : ℝ) ≤ (B : ℝ) / (A : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hkB) (le_of_lt hA_pos)
      have hcont : ContinuousOn (fun s : ℝ => Real.log ‖u - (s : ℂ)‖)
          (uIcc (((k - 1 : ℕ) : ℝ) / (A : ℝ)) ((k : ℝ) / (A : ℝ))) := by
        rw [uIcc_of_le hle_end]
        refine ContinuousOn.comp Real.continuousOn_log (by fun_prop : Continuous (fun s : ℝ => ‖u - (s : ℂ)‖)).continuousOn ?_
        intro s hs
        have hpos : 0 < (u - (s : ℂ)).re := by simp; linarith [hs.2]
        exact ne_of_gt (norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hpos; linarith)
      have hmono : ∫ _ in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u - (((k : ℝ) / (A : ℝ)) : ℂ)‖ ≤
          ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u - (s : ℂ)‖ := by
        refine intervalIntegral.integral_mono_on hle_end intervalIntegrable_const hcont.intervalIntegrable fun s hs => ?_
        have hre_k : 0 < (u - (((k : ℝ) / (A : ℝ)) : ℂ)).re := by simp; linarith [hu_gt_BA, hkA_le]
        have hne_k : ‖u - (((k : ℝ) / (A : ℝ)) : ℂ)‖ > 0 :=
          norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hre_k; linarith
        refine Real.log_le_log hne_k ?_
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero, div_ofReal_re, div_ofReal_im, natCast_re, natCast_im, zero_div]
        nlinarith [hs.2, hu_gt_BA, hkA_le]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : (k : ℝ) / (A : ℝ) - ((k - 1 : ℕ) : ℝ) / (A : ℝ) = 1 / (A : ℝ) := by
        rw [Nat.cast_sub hk1]; push_cast; ring
      rw [hlen] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt hA_pos)
      have hA_cancel : (A : ℝ) * (1 / (A : ℝ) * Real.log ‖u - (((k : ℝ) / (A : ℝ)) : ℂ)‖) =
          Real.log ‖u - (((k : ℝ) / (A : ℝ)) : ℂ)‖ := by field_simp [ne_of_gt hA_pos]
      linarith
    have hsum_piece := Finset.sum_le_sum hpiece
    rw [← Finset.mul_sum] at hsum_piece
    have htel : ∑ k ∈ Finset.Icc 1 B, ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u - (s : ℂ)‖ =
        ∫ s in (0 : ℝ)..((B : ℝ) / (A : ℝ)), Real.log ‖u - (s : ℂ)‖ := by
      have hgen : ∀ m : ℕ, m ≤ B →
          ∑ k ∈ Finset.Icc 1 m, ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u - (s : ℂ)‖ =
            ∫ s in (0 : ℝ)..((m : ℝ) / (A : ℝ)), Real.log ‖u - (s : ℂ)‖ := by
        intro m hm
        induction m with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
          have hrA : ((r + 1 : ℕ) : ℝ) / (A : ℝ) ≤ (B : ℝ) / (A : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hm) (le_of_lt hA_pos)
          have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (B : ℝ) / (A : ℝ) →
              IntervalIntegrable (fun s : ℝ => Real.log ‖u - (s : ℂ)‖) volume a b := by
            intro a b ha hab hb
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hab]
            refine ContinuousOn.comp Real.continuousOn_log (by fun_prop : Continuous (fun s : ℝ => ‖u - (s : ℂ)‖)).continuousOn ?_
            intro s hs
            have hpos : 0 < (u - (s : ℂ)).re := by simp; linarith [hs.2]
            exact ne_of_gt (norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hpos; linarith)
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_all 0 ((r : ℝ) / (A : ℝ)) (le_refl _) (by positivity) (by
              have : (r : ℝ) / (A : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (A : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (le_of_lt hA_pos)
              linarith))
            (hint_all ((r : ℝ) / (A : ℝ)) (((r + 1 : ℕ) : ℝ) / (A : ℝ)) (by positivity)
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (le_of_lt hA_pos)) hrA)
      exact hgen B (le_refl B)
    rw [htel] at hsum_piece; exact hsum_piece
  -- Step 2: Denominator sum ≥ `A log A + A ∫_0^1 log ‖u + s‖ ds + log (1/2)`
  have hden_ge : (A : ℝ) * Real.log (A : ℝ) + (A : ℝ) * (((u + 1) * Complex.log (u + 1) - u * Complex.log u).re - 1) +
      Real.log (1 / 2 : ℝ) ≤
      ∑ j ∈ Finset.range (A + 1), Real.log ‖t + ((j : ℚ) : ℂ)‖ := by
    have hsplit : Finset.range (A + 1) = insert 0 (Finset.Icc 1 A) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0_ge : Real.log (1 / 2 : ℝ) ≤ Real.log ‖t + ((0 : ℚ) : ℂ)‖ := by
      simp only [Rat.cast_zero, add_zero]
      refine Real.log_le_log (by norm_num) ?_
      exact le_trans ht_pos (le_trans (le_abs_self _) (Complex.abs_re_le_norm t))
    have hscale_k : ∀ k ∈ Finset.Icc 1 A,
        Real.log ‖t + ((k : ℚ) : ℂ)‖ = Real.log (A : ℝ) + Real.log ‖u + (((k : ℝ) / (A : ℝ)) : ℂ)‖ := by
      intro k _
      have htk : t + ((k : ℚ) : ℂ) = (A : ℂ) * (u + (((k : ℝ) / (A : ℝ)) : ℂ)) := by
        unfold u; have hAc : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hAc]
      have hne : u + (((k : ℝ) / (A : ℝ)) : ℂ) ≠ 0 := fun h0 => by
        have hre := congrArg Complex.re h0; simp at hre; linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (le_of_lt hA_pos)]
      rw [htk, norm_mul, Complex.norm_natCast, Real.log_mul (ne_of_gt hA_pos) (norm_ne_zero_iff.mpr hne)]
    rw [Finset.sum_congr rfl hscale_k, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
    have hcard : A + 1 - 1 = A := by omega
    rw [hcard, nsmul_eq_mul]
    have hpiece : ∀ k ∈ Finset.Icc 1 A,
        (A : ℝ) * ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u + (s : ℂ)‖ ≤
          Real.log ‖u + (((k : ℝ) / (A : ℝ)) : ℂ)‖ := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hle_end : ((k - 1 : ℕ) : ℝ) / (A : ℝ) ≤ (k : ℝ) / (A : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (le_of_lt hA_pos)
      have hcont : ContinuousOn (fun s : ℝ => Real.log ‖u + (s : ℂ)‖)
          (uIcc (((k - 1 : ℕ) : ℝ) / (A : ℝ)) ((k : ℝ) / (A : ℝ))) := by
        rw [uIcc_of_le hle_end]
        refine ContinuousOn.comp Real.continuousOn_log (by fun_prop : Continuous (fun s : ℝ => ‖u + (s : ℂ)‖)).continuousOn ?_
        intro s hs
        have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hA_pos)) hs.1
        have hpos : 0 < (u + (s : ℂ)).re := by simp; linarith
        exact ne_of_gt (norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hpos; linarith)
      have hmono : ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u + (s : ℂ)‖ ≤
          ∫ _ in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u + (((k : ℝ) / (A : ℝ)) : ℂ)‖ := by
        refine intervalIntegral.integral_mono_on hle_end hcont.intervalIntegrable intervalIntegrable_const fun s hs => ?_
        have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hA_pos)) hs.1
        have hre_s : 0 < (u + (s : ℂ)).re := by simp; linarith [hu_ge, hs0]
        have hne_s : 0 < ‖u + (s : ℂ)‖ :=
          norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hre_s; linarith
        refine Real.log_le_log hne_s ?_
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero, div_ofReal_re, div_ofReal_im, natCast_re, natCast_im, zero_div]
        nlinarith [hs.2, hu_ge, hs0]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : (k : ℝ) / (A : ℝ) - ((k - 1 : ℕ) : ℝ) / (A : ℝ) = 1 / (A : ℝ) := by
        rw [Nat.cast_sub hk1]; push_cast; ring
      rw [hlen] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt hA_pos)
      have hA_cancel : (A : ℝ) * (1 / (A : ℝ) * Real.log ‖u + (((k : ℝ) / (A : ℝ)) : ℂ)‖) =
          Real.log ‖u + (((k : ℝ) / (A : ℝ)) : ℂ)‖ := by field_simp [ne_of_gt hA_pos]
      linarith
    have hsum_piece := Finset.sum_le_sum hpiece
    rw [← Finset.mul_sum] at hsum_piece
    have htel : ∑ k ∈ Finset.Icc 1 A, ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u + (s : ℂ)‖ =
        ∫ s in (0 : ℝ)..(1 : ℝ), Real.log ‖u + (s : ℂ)‖ := by
      have hgen : ∀ m : ℕ, m ≤ A →
          ∑ k ∈ Finset.Icc 1 m, ∫ s in (((k - 1 : ℕ) : ℝ) / (A : ℝ))..((k : ℝ) / (A : ℝ)), Real.log ‖u + (s : ℂ)‖ =
            ∫ s in (0 : ℝ)..((m : ℝ) / (A : ℝ)), Real.log ‖u + (s : ℂ)‖ := by
        intro m hm
        induction m with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
          have hint_all : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
              IntervalIntegrable (fun s : ℝ => Real.log ‖u + (s : ℂ)‖) volume a b := by
            intro a b ha hab
            refine ContinuousOn.intervalIntegrable ?_
            rw [uIcc_of_le hab]
            refine ContinuousOn.comp Real.continuousOn_log (by fun_prop : Continuous (fun s : ℝ => ‖u + (s : ℂ)‖)).continuousOn ?_
            intro s hs
            have hpos : 0 < (u + (s : ℂ)).re := by simp; linarith [hs.1]
            exact ne_of_gt (norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hpos; linarith)
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_all 0 ((r : ℝ) / (A : ℝ)) (le_refl _) (by positivity))
            (hint_all ((r : ℝ) / (A : ℝ)) (((r + 1 : ℕ) : ℝ) / (A : ℝ)) (by positivity)
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (le_of_lt hA_pos)))
      have hAA : (A : ℝ) / (A : ℝ) = 1 := div_self (ne_of_gt hA_pos)
      simpa [hAA] using hgen A (le_refl A)
    rw [htel, integral_log_norm_add (u := u) (by linarith [hu_ge])] at hsum_piece
    have h0_ge' : Real.log (1 / 2 : ℝ) ≤ Real.log ‖t + (((0 : ℕ) : ℚ) : ℂ)‖ := by simpa using h0_ge
    linarith only [h0_ge', hsum_piece]
  -- Step 3: Evaluate both integrals and relate `u - B/A` to `u - 1/8` via `VR_add_real_le`!
  -- Notice `u - B/A = (u + 1/(2A)) - 1/8`!
  -- Even simpler: compare `VR (u + δ)` with `VR u` where `δ = 1 / (2 * A)`!
  -- Actually, in `integral_log_norm_sub` with `a = B/A = 1/8 - δ`, `u - (B/A) = (u - 1/8) + δ`!
  -- Look: `((u - B/A) * log(u - B/A)).re` vs `((u - 1/8) * log(u - 1/8)).re`:
  -- We ALREADY proved `VR (v + δ) - VR v ≤ 2 δ (log(2/δ) + 1)`!
  -- Wait: for `z = u - 1/8` (`z.re ≥ 0`), let's bound `-((z + δ) * log(z + δ)).re + (z * log z).re`!
  -- Note `(z + δ) * log(z + δ) - z * log z = ∫_0^δ (log(z + s) + 1) ds`!
  -- Its real part is `∫_0^δ (log ‖z + s‖ + 1) ds ≥ ∫_0^δ (log s + 1) ds = δ log δ`!
  -- SO `-((z + δ) * log(z + δ)).re ≤ -(z * log z).re - δ log δ`!!
  -- Multiplying by `2 A` with `δ = 1/(2A)` gives `-2 A δ log δ = log(2 A)`!!
  have hfacA := log_factorial_le A hA1
  have hfacB := log_factorial_ge B hB1
  have hint1 := integral_log_norm_sub (a := (B : ℝ) / (A : ℝ)) (by positivity) hu_gt_BA
  set δ : ℝ := 1 / (2 * (A : ℝ))
  have hδ0 : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 24 := by
    unfold δ; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (12 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 12 ≤ A by omega)
    linarith
  -- Direct FTC bound on `(z + δ) log(z + δ) - z log z` for `z = u - 1/8` (`z.re ≥ 0`):
  have hshift_z : ((u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ))).re -
      ((u - (((B : ℝ) / (A : ℝ)) : ℂ)) * Complex.log (u - (((B : ℝ) / (A : ℝ)) : ℂ))).re ≤
      -δ * Real.log δ := by
    set z : ℂ := u - (1 / 8 : ℂ)
    have hz_re : 0 ≤ z.re := by simp [z]; linarith
    have hz_eq : u - (((B : ℝ) / (A : ℝ)) : ℂ) = z + (δ : ℂ) := by
      unfold z δ
      have h1 : ((B : ℝ) : ℂ) / ((A : ℝ) : ℂ) = ((1 / 8 - 1 / (2 * (A : ℝ)) : ℝ) : ℂ) := by rw [← Complex.ofReal_div, hBA_eq]
      rw [h1]; push_cast; ring
    rw [hz_eq]
    have hstep_z : ∀ ε : ℝ, 0 < ε → ε < δ →
        ((z + (ε : ℂ)) * Complex.log (z + (ε : ℂ))).re -
          ((z + (δ : ℂ)) * Complex.log (z + (δ : ℂ))).re ≤
          -(δ * Real.log δ - ε * Real.log ε) := by
      intro ε hε0 hεδ
      have hd : ∀ s ∈ uIcc ε δ,
          HasDerivAt (fun x : ℝ => ((z + (x : ℂ)) * Complex.log (z + (x : ℂ))).re)
            (Real.log ‖z + (s : ℂ)‖ + 1) s := by
        intro s hs
        rw [uIcc_of_le (le_of_lt hεδ)] at hs
        have hpos : 0 < (z + (s : ℂ)).re := by simp; linarith [hs.1]
        have hslit : z + (s : ℂ) ∈ Complex.slitPlane := Or.inl hpos
        have h1 : HasDerivAt (fun x : ℝ => z + (x : ℂ)) (1 : ℂ) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_add z
        have hlog : HasDerivAt (fun x : ℝ => Complex.log (z + (x : ℂ))) ((1 : ℂ) / (z + (s : ℂ))) s := by
          have := (Complex.hasDerivAt_log hslit).scomp s h1
          simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using this
        have hprod := h1.mul hlog
        have hne : z + (s : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
        have hval : (1 : ℂ) * Complex.log (z + (s : ℂ)) + (z + (s : ℂ)) * ((1 : ℂ) / (z + (s : ℂ))) =
            Complex.log (z + (s : ℂ)) + 1 := by field_simp [hne]
        rw [hval] at hprod
        have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hprod
        simpa [Function.comp_def, Complex.log_re] using hre_d
      have hcont : ContinuousOn (fun s : ℝ => Real.log ‖z + (s : ℂ)‖ + 1) (uIcc ε δ) := by
        rw [uIcc_of_le (le_of_lt hεδ)]
        refine (ContinuousOn.comp Real.continuousOn_log
          (by fun_prop : Continuous (fun s : ℝ => ‖z + (s : ℂ)‖)).continuousOn fun s hs => ?_).add continuousOn_const
        have hpos : 0 < (z + (s : ℂ)).re := by simp; linarith [hs.1]
        exact ne_of_gt (norm_pos_iff.mpr fun h0 => by rw [h0, zero_re] at hpos; linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      have hint_low : ∫ s in ε..δ, (Real.log s + 1) = δ * Real.log δ - ε * Real.log ε := by
        have h1 := integral_log_Icc ε δ hε0 (le_of_lt hεδ)
        rw [intervalIntegral.integral_add (by
          refine (Real.continuousOn_log.mono fun s hs => ?_).intervalIntegrable
          rw [uIcc_of_le (le_of_lt hεδ)] at hs; exact ne_of_gt (lt_of_lt_of_le hε0 hs.1)) intervalIntegrable_const,
          h1, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hmono : ∫ s in ε..δ, (Real.log s + 1) ≤ ∫ s in ε..δ, (Real.log ‖z + (s : ℂ)‖ + 1) := by
        refine intervalIntegral.integral_mono_on (le_of_lt hεδ) ?_ hcont.intervalIntegrable fun s hs => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le (le_of_lt hεδ)]
          exact (Real.continuousOn_log.mono fun s hs => ne_of_gt (lt_of_lt_of_le hε0 hs.1)).add continuousOn_const
        · have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
          have hle : s ≤ ‖z + (s : ℂ)‖ := by
            have h1 : s ≤ (z + (s : ℂ)).re := by simp; linarith
            exact le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
          linarith [Real.log_le_log hs0 hle]
      linarith [hftc, hint_low, hmono]
    -- Let `ε → 0⁺`
    have hmul_log_0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    have hz_tend : Tendsto (fun ε : ℝ => ((z + (ε : ℂ)) * Complex.log (z + (ε : ℂ))).re)
        (𝓝[>] 0) (𝓝 (z * Complex.log z).re) := by
      by_cases hz0 : z = 0
      · rw [hz0]; simp only [zero_mul, zero_re]
        refine hmul_log_0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [zero_add, ← Complex.ofReal_log (le_of_lt (mem_Ioi.mp hε))]; simp
      · have hslit : z ∈ Complex.slitPlane := by
          by_cases hre : 0 < z.re
          · exact Or.inl hre
          · exact Or.inr fun him => hz0 (Complex.ext (by simp; linarith [hz_re, hre]) (by simpa using him))
        have h1 : ContinuousAt (fun w : ℂ => (w * Complex.log w).re) z :=
          Complex.continuous_re.continuousAt.comp (continuousAt_id.mul (Complex.hasDerivAt_log hslit).continuousAt)
        have h1' : ContinuousAt (fun w : ℂ => (w * Complex.log w).re) (z + ((0 : ℝ) : ℂ)) := by simpa using h1
        have h2 : ContinuousAt (fun ε : ℝ => z + (ε : ℂ)) 0 := by fun_prop
        have h3 := (h1'.comp (f := fun ε : ℝ => z + (ε : ℂ)) h2).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using h3
    have hLHS := hz_tend.sub (tendsto_const_nhds (x := ((z + (δ : ℂ)) * Complex.log (z + (δ : ℂ))).re))
    have hRHS : Tendsto (fun ε : ℝ => -(δ * Real.log δ - ε * Real.log ε)) (𝓝[>] 0) (𝓝 (-δ * Real.log δ)) := by
      have h := (tendsto_const_nhds (x := δ * Real.log δ)).sub hmul_log_0 |>.neg
      simpa [neg_mul] using h
    exact le_of_tendsto_of_tendsto hLHS hRHS (by
      filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε; exact hstep_z ε hε.1 hε.2)
  -- Now combine all pieces algebraically!
  rw [hint1] at hnum_le
  have hlogA_diff : (A : ℝ) * (Real.log ((A : ℝ) + 1) - Real.log (A : ℝ)) ≤ 1 := by
    rw [← Real.log_div (by positivity) (ne_of_gt hA_pos)]
    have hle : Real.log (((A : ℝ) + 1) / (A : ℝ)) ≤ ((A : ℝ) + 1) / (A : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hA_pos)
    have heq : (A : ℝ) * (((A : ℝ) + 1) / (A : ℝ) - 1) = 1 := by field_simp [ne_of_gt hA_pos]; ring
    linarith only [hmul, heq]
  have hlogA1_le : Real.log ((A : ℝ) + 1) ≤ Real.log (A : ℝ) + 1 := by
    have h1 : Real.log ((A : ℝ) + 1) - Real.log (A : ℝ) ≤ 1 / (A : ℝ) := by
      rw [le_div_iff₀ hA_pos]; linarith only [hlogA_diff]
    have h2 : 1 / (A : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hA1) (le_of_lt hA_pos)
    linarith only [h1, h2]
  -- `2 * B * log(A / B) ≤ (3/4) * A * log 2 + 2`
  have hlog_AB : 2 * (B : ℝ) * (Real.log (A : ℝ) - Real.log (B : ℝ)) ≤ (3 / 4 : ℝ) * (A : ℝ) * Real.log 2 + 2 := by
    rw [← Real.log_div (ne_of_gt hA_pos) (ne_of_gt hB_pos)]
    have hratio : (A : ℝ) / (B : ℝ) = 8 * (1 + 1 / (2 * (B : ℝ))) := by
      field_simp [ne_of_gt hB_pos]; linarith only [hAB_r]
    rw [hratio, Real.log_mul (by norm_num) (by positivity)]
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have hlog_eps : Real.log (1 + 1 / (2 * (B : ℝ))) ≤ 1 / (2 * (B : ℝ)) := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (2 * (B : ℝ)))]
    have h1 : 2 * (B : ℝ) * Real.log (1 + 1 / (2 * (B : ℝ))) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_eps (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ))
      have hcan : 2 * (B : ℝ) * (1 / (2 * (B : ℝ))) = 1 := by field_simp [ne_of_gt hB_pos]
      linarith only [hmul, hcan]
    rw [hlog8]
    have hlog2_nn : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    have h2B : 2 * (B : ℝ) ≤ (A : ℝ) / 4 := by linarith only [hAB_r]
    have h2B_log : 2 * (B : ℝ) * (3 * Real.log 2) ≤ (A : ℝ) / 4 * (3 * Real.log 2) :=
      mul_le_mul_of_nonneg_right h2B (by positivity)
    linarith only [h1, h2B_log]
  have hlog_half : -Real.log (1 / 2 : ℝ) ≤ 1 := by
    rw [one_div, Real.log_inv, neg_neg]
    exact le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hshift_scaled : 2 * (A : ℝ) * (((u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ))).re -
      ((u - (((B : ℝ) / (A : ℝ)) : ℂ)) * Complex.log (u - (((B : ℝ) / (A : ℝ)) : ℂ))).re) ≤
      Real.log (A : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hshift_z (by positivity : (0 : ℝ) ≤ 2 * (A : ℝ))
    have hcan : 2 * (A : ℝ) * (-δ * Real.log δ) = Real.log (2 * (A : ℝ)) := by
      unfold δ; rw [one_div, Real.log_inv]; field_simp [ne_of_gt hA_pos]
    rw [hcan, Real.log_mul (by norm_num) (ne_of_gt hA_pos)] at hmul
    linarith only [hmul, Real.log_two_lt_d9]
  have hlogA_pos : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg (by exact_mod_cast hA1)
  have hVR_expand : (A : ℝ) * VR u =
      (A : ℝ) * (3 * (u * Complex.log u).re - 2 * ((u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ))).re -
        ((u + 1) * Complex.log (u + 1)).re + (3 / 4 : ℝ) * Real.log 2) := by
    unfold VR
    have hlog18 : -(1 / 4 : ℝ) * Real.log (1 / 8 : ℝ) = (3 / 4 : ℝ) * Real.log 2 := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) by norm_num, Real.log_zpow]; push_cast; ring
    rw [hlog18]; simp only [sub_re, mul_assoc, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]; ring
  have hB_def : 2 * (B : ℝ) = (A : ℝ) / 4 - 1 := by linarith only [hAB_r]
  have hcomb_int : 2 * ((A : ℝ) * ((u * Complex.log u - (u - (((B : ℝ) / (A : ℝ)) : ℂ)) * Complex.log (u - (((B : ℝ) / (A : ℝ)) : ℂ))).re - (B : ℝ) / (A : ℝ))) -
      (A : ℝ) * (((u + 1) * Complex.log (u + 1) - u * Complex.log u).re - 1) =
      (A : ℝ) * (3 * (u * Complex.log u).re - 2 * ((u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ))).re -
        ((u + 1) * Complex.log (u + 1)).re) +
      2 * (A : ℝ) * (((u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ))).re -
        ((u - (((B : ℝ) / (A : ℝ)) : ℂ)) * Complex.log (u - (((B : ℝ) / (A : ℝ)) : ℂ))).re) +
      (A : ℝ) - 2 * (B : ℝ) := by
    have hBA_mul : (A : ℝ) * ((B : ℝ) / (A : ℝ)) = (B : ℝ) := mul_div_cancel₀ _ (ne_of_gt hA_pos)
    simp only [sub_re]
    linear_combination -2 * hBA_mul
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast2]
  have hnum_le' : ∑ j ∈ Finset.range B, Real.log ‖t + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ≤
      (B : ℝ) * Real.log (A : ℝ) + (A : ℝ) * ((u * Complex.log u - (u - (((B : ℝ) / (A : ℝ)) : ℂ)) * Complex.log (u - (((B : ℝ) / (A : ℝ)) : ℂ))).re - (B : ℝ) / (A : ℝ)) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using hnum_le
  have hstep_fac : Real.log (A.factorial : ℝ) - 2 * Real.log (B.factorial : ℝ) +
      2 * ((B : ℝ) * Real.log (A : ℝ)) - (A : ℝ) * Real.log (A : ℝ) - Real.log (1 / 2 : ℝ) ≤
      (3 / 4 : ℝ) * (A : ℝ) * Real.log 2 - (A : ℝ) + 2 * (B : ℝ) + Real.log (A : ℝ) + 5 := by
    linarith only [hfacA, hfacB, hlogA_diff, hlogA1_le, hlog_AB, hlog_half]
  have hstep_int : 2 * ((A : ℝ) * ((u * Complex.log u - (u - (((B : ℝ) / (A : ℝ)) : ℂ)) * Complex.log (u - (((B : ℝ) / (A : ℝ)) : ℂ))).re - (B : ℝ) / (A : ℝ))) -
      (A : ℝ) * (((u + 1) * Complex.log (u + 1) - u * Complex.log u).re - 1) ≤
      (A : ℝ) * (3 * (u * Complex.log u).re - 2 * ((u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ))).re -
        ((u + 1) * Complex.log (u + 1)).re) + Real.log (A : ℝ) + 1 + (A : ℝ) - 2 * (B : ℝ) := by
    linarith only [hcomb_int, hshift_scaled]
  have hVR_split : (A : ℝ) * VR u =
      (A : ℝ) * (3 * (u * Complex.log u).re - 2 * ((u - (1 / 8 : ℂ)) * Complex.log (u - (1 / 8 : ℂ))).re -
        ((u + 1) * Complex.log (u + 1)).re) + (3 / 4 : ℝ) * (A : ℝ) * Real.log 2 := by
    rw [hVR_expand]; ring
  linarith only [hnum_le', hden_ge, hstep_fac, hstep_int, hVR_split, hlogA_pos]

/-- Uniform shift bound for `RqC q` when adding an imaginary part `|y| ≤ 1/2`:
`‖RqC q ((s : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 2 * ‖RqC q (s : ℂ)‖` for `x0 q ≤ s`. -/
lemma norm_RqC_imag_shift_le {q : ℕ} {s y : ℝ} (hs : x0 q ≤ s) (hy : |y| ≤ 1 / 2) :
    ‖RqC q ((s : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp 2 * ‖RqC q (s : ℂ)‖ := by
  set A : ℕ := paramA q
  set B : ℕ := paramB q
  rw [norm_RqC_eq, norm_RqC_eq]
  have hden_le : ∏ j ∈ Finset.range (A + 1), ‖(s : ℂ) + ((j : ℚ) : ℂ)‖ ≤
      ∏ j ∈ Finset.range (A + 1), ‖((s : ℂ) + (y : ℂ) * I) + ((j : ℚ) : ℂ)‖ := by
    gcongr with j _
    have hre : (((s : ℂ) + (y : ℂ) * I) + ((j : ℚ) : ℂ)).re = s + (j : ℝ) := by simp
    have hre0 : ‖(s : ℂ) + ((j : ℚ) : ℂ)‖ = |s + (j : ℝ)| := by
      have : (s : ℂ) + ((j : ℚ) : ℂ) = ((s + (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [hre0, ← hre]; exact Complex.abs_re_le_norm _
  have hden_pos : 0 < ∏ j ∈ Finset.range (A + 1), ‖(s : ℂ) + ((j : ℚ) : ℂ)‖ := by
    refine Finset.prod_pos fun j _ => norm_pos_iff.mpr fun h0 => ?_
    have hre := congrArg Complex.re h0; simp at hre
    unfold x0 at hs; linarith [Nat.cast_nonneg (α := ℝ) B, Nat.cast_nonneg (α := ℝ) j]
  have hnum_le : (∏ j ∈ Finset.range B, ‖((s : ℂ) + (y : ℂ) * I) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖) ^ 2 ≤
      Real.exp 2 * (∏ j ∈ Finset.range B, ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    have hfac : ∀ j ∈ Finset.range B,
        ‖((s : ℂ) + (y : ℂ) * I) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2 ≤
          Real.exp (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) *
            ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2 := by
      intro j _
      set d : ℝ := s + (-(B : ℝ) + (j : ℝ))
      have hd_ge : ((2 * j + 1 : ℕ) : ℝ) / 2 ≤ d := by
        unfold d; unfold x0 at hs; change (B : ℝ) + 1 / 2 ≤ s at hs; push_cast; linarith
      have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge
      have hlhs : ‖((s : ℂ) + (y : ℂ) * I) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2 = d ^ 2 + y ^ 2 := by
        have heq : ((s : ℂ) + (y : ℂ) * I) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ) = (d : ℂ) + (y : ℂ) * I := by
          unfold d; push_cast; ring
        rw [heq, Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hrhs : ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2 = d ^ 2 := by
        have heq : (s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ) = (d : ℂ) := by unfold d; push_cast; ring
        rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hlhs, hrhs]
      have hy2 : y ^ 2 ≤ 1 / 4 := by
        have := abs_le.mp hy; nlinarith
      have hratio : y ^ 2 / d ^ 2 ≤ 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
        have hd2 : ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ d ^ 2 := by nlinarith [hd_ge, Nat.cast_nonneg (α := ℝ) (2 * j + 1)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hy2, hd2]
      have hexp := Real.add_one_le_exp (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2)
      have h1 : d ^ 2 + y ^ 2 = (1 + y ^ 2 / d ^ 2) * d ^ 2 := by field_simp [ne_of_gt hd_pos]
      rw [h1]
      exact mul_le_mul_of_nonneg_right (by linarith [hratio, hexp]) (sq_nonneg d)
    calc ∏ j ∈ Finset.range B, ‖((s : ℂ) + (y : ℂ) * I) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2
        ≤ ∏ j ∈ Finset.range B, (Real.exp (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) *
            ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2) := by
          gcongr with j hj; exact hfac j hj
      _ = (∏ j ∈ Finset.range B, Real.exp (1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2)) *
            ∏ j ∈ Finset.range B, ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2 := Finset.prod_mul_distrib
      _ ≤ Real.exp 2 * ∏ j ∈ Finset.range B, ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => sq_nonneg _)
          rw [← Real.exp_sum]
          refine Real.exp_le_exp.mpr ?_
          have hsum_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / ((2 * N + 1 : ℕ) : ℝ) := by
            intro N
            induction N with
            | zero => norm_num
            | succ r ih =>
              rw [Finset.sum_range_succ]
              by_cases hr : r = 0
              · subst hr; norm_num
              · have hstep : (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 2 ≤
                    1 / ((2 * r + 1 : ℕ) : ℝ) - 1 / ((2 * (r + 1) + 1 : ℕ) : ℝ) := by
                  push_cast
                  rw [div_sub_div _ _ (by positivity) (by positivity)]
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast (Nat.pos_of_ne_zero hr)]
                linarith
          have hB_le := hsum_le B
          have hpos : (0 : ℝ) < 1 / ((2 * B + 1 : ℕ) : ℝ) := by positivity
          linarith
  have hscale_nn : (0 : ℝ) ≤ (A.factorial : ℝ) / ((B.factorial : ℝ) ^ 2) := by positivity
  calc ((A.factorial : ℝ) / ((B.factorial : ℝ) ^ 2)) *
        (∏ j ∈ Finset.range B, ‖((s : ℂ) + (y : ℂ) * I) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖) ^ 2 /
        ∏ j ∈ Finset.range (A + 1), ‖((s : ℂ) + (y : ℂ) * I) + ((j : ℚ) : ℂ)‖
      ≤ ((A.factorial : ℝ) / ((B.factorial : ℝ) ^ 2)) *
          (Real.exp 2 * (∏ j ∈ Finset.range B, ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖) ^ 2) /
          ∏ j ∈ Finset.range (A + 1), ‖(s : ℂ) + ((j : ℚ) : ℂ)‖ := by
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hscale_nn) hden_pos hden_le
    _ = Real.exp 2 * (((A.factorial : ℝ) / ((B.factorial : ℝ) ^ 2)) *
          (∏ j ∈ Finset.range B, ‖(s : ℂ) + ((-(B : ℚ) + (j : ℚ) : ℚ) : ℂ)‖) ^ 2 /
          ∏ j ∈ Finset.range (A + 1), ‖(s : ℂ) + ((j : ℚ) : ℂ)‖) := by ring

/-! ### Part 3: Uniform Circle Probability Measure & Discrete Frostman Inequality -/

/-- Uniform probability measure on the circle `sphere c r` pushed forward from `Ioc 0 (2π)`. -/
noncomputable def circleProbMeasure (c : ℂ) (r : ℝ) : Measure ℂ :=
  Measure.map (circleMap c r)
    ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun _ => ENNReal.ofReal (1 / (2 * Real.pi))))

lemma circleProbMeasure_univ (c : ℂ) (r : ℝ) :
    circleProbMeasure c r univ = 1 := by
  unfold circleProbMeasure
  rw [Measure.map_apply (continuous_circleMap c r).measurable MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_const]
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have h1 : 1 / (2 * Real.pi) * (2 * Real.pi) = 1 := by field_simp [ne_of_gt Real.pi_pos]
  rw [h1, ENNReal.ofReal_one]

instance instIsProbabilityMeasure_circleProbMeasure (c : ℂ) (r : ℝ) :
    IsProbabilityMeasure (circleProbMeasure c r) :=
  ⟨circleProbMeasure_univ c r⟩

lemma circleProbMeasure_supp (c : ℂ) {r : ℝ} (hr : 0 < r) :
    circleProbMeasure c r (Metric.closedBall c r)ᶜ = 0 := by
  unfold circleProbMeasure
  rw [Measure.map_apply (continuous_circleMap c r).measurable Metric.isClosed_closedBall.measurableSet.compl]
  have hempty : circleMap c r ⁻¹' (Metric.closedBall c r)ᶜ = ∅ := by
    ext θ; simp only [mem_preimage, mem_compl_iff, Metric.mem_closedBall, mem_empty_iff_false, iff_false, not_not]
    rw [dist_eq_norm, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [hempty, measure_empty]

lemma circleProbMeasure_noAtoms (c : ℂ) {r : ℝ} (hr : 0 < r) :
    NullSingletonClass (circleProbMeasure c r) := by
  refine ⟨fun w => ?_⟩
  unfold circleProbMeasure
  rw [Measure.map_apply (continuous_circleMap c r).measurable (measurableSet_singleton w),
    withDensity_apply _ ((continuous_circleMap c r).measurable (measurableSet_singleton w))]
  have hsub : (circleMap c r ⁻¹' {w} ∩ Ioc (0 : ℝ) (2 * Real.pi)).Subsingleton := by
    intro θ₁ hθ₁ θ₂ hθ₂
    have he1 : circleMap c r θ₁ = w := hθ₁.1
    have he2 : circleMap c r θ₂ = w := hθ₂.1
    have heq : Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₂ : ℂ) * I) := by
      have h := he1.trans he2.symm
      unfold circleMap at h
      have hsub' : (r : ℂ) * Complex.exp ((θ₁ : ℂ) * I) = (r : ℂ) * Complex.exp ((θ₂ : ℂ) * I) := by
        linear_combination h
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) hsub'
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    obtain ⟨n, hn⟩ := heq
    have hdiff : θ₁ - θ₂ = (n : ℝ) * (2 * Real.pi) := by
      have h1 : ((θ₁ : ℂ) * I - (θ₂ : ℂ) * I).im = θ₁ - θ₂ := by simp
      have h2 : ((n : ℂ) * (2 * (Real.pi : ℂ) * I)).im = (n : ℝ) * (2 * Real.pi) := by simp
      have h3 : (θ₁ : ℂ) * I - (θ₂ : ℂ) * I = (n : ℂ) * (2 * (Real.pi : ℂ) * I) := by linear_combination hn
      rw [← h1, h3, h2]
    have hlt1 : -(2 * Real.pi) < θ₁ - θ₂ := by linarith [hθ₁.2.1, hθ₂.2.2]
    have hlt2 : θ₁ - θ₂ < 2 * Real.pi := by linarith [hθ₁.2.2, hθ₂.2.1]
    have hn0 : n = 0 := by
      have hpi : 0 < 2 * Real.pi := by positivity
      have h1 : (-1 : ℝ) < (n : ℝ) := by nlinarith
      have h2 : (n : ℝ) < (1 : ℝ) := by nlinarith
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    subst hn0; simp at hdiff; linarith
  have hmeas0 : volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)) (circleMap c r ⁻¹' {w}) = 0 := by
    rw [Measure.restrict_apply ((continuous_circleMap c r).measurable (measurableSet_singleton w))]
    exact hsub.countable.measure_zero volume
  exact setLIntegral_measure_zero _ _ hmeas0

/-- Integration against `circleProbMeasure c r` equals `circleAverage f c r`. -/
lemma integral_circleProbMeasure {c : ℂ} {r : ℝ} {f : ℂ → ℝ}
    (hf : AEStronglyMeasurable f (circleProbMeasure c r)) :
    ∫ z, f z ∂(circleProbMeasure c r) = circleAverage f c r := by
  unfold circleProbMeasure circleAverage
  rw [integral_map (continuous_circleMap c r).measurable.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul measurable_const (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have htoR : (ENNReal.ofReal (1 / (2 * Real.pi))).toReal = (2 * Real.pi)⁻¹ := by
    rw [ENNReal.toReal_ofReal (by positivity), one_div]
  simp only [htoR, smul_eq_mul, MeasureTheory.integral_const_mul,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- Integrability of `Real.log ‖z - a‖` against `circleProbMeasure c r` for `r > 0`. -/
lemma integrable_log_norm_sub_circleProbMeasure (c a : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : ℂ => Real.log ‖z - a‖) (circleProbMeasure c r) := by
  have hci : CircleIntegrable (fun z : ℂ => Real.log ‖z - a‖) c r :=
    MeromorphicOn.circleIntegrable_log_norm (fun _ _ => by fun_prop)
  have hint_Ioc : IntegrableOn (fun θ : ℝ => Real.log ‖circleMap c r θ - a‖) (Ioc 0 (2 * Real.pi)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hci
  unfold circleProbMeasure
  have hmeas : AEStronglyMeasurable (fun z : ℂ => Real.log ‖z - a‖)
      (Measure.map (circleMap c r) ((volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
        (fun _ => ENNReal.ofReal (1 / (2 * Real.pi))))) :=
    (Real.measurable_log.comp (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable
  rw [integrable_map_measure hmeas (continuous_circleMap c r).measurable.aemeasurable]
  rw [integrable_withDensity_iff_integrable_smul₀' measurable_const.aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have htoR : (ENNReal.ofReal (1 / (2 * Real.pi))).toReal = 1 / (2 * Real.pi) := ENNReal.toReal_ofReal (by positivity)
  refine (hint_Ioc.const_mul (1 / (2 * Real.pi))).congr (Eventually.of_forall fun θ => ?_)
  simp only [htoR, smul_eq_mul]; rfl

/-- Exact evaluation of `∫ z, Real.log ‖z - a‖ ∂(circleProbMeasure c r)` via Jensen's formula. -/
lemma integral_log_norm_sub_circleProbMeasure (c a : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ z, Real.log ‖z - a‖ ∂(circleProbMeasure c r) = Real.log r + Real.posLog (r⁻¹ * ‖c - a‖) := by
  rw [integral_circleProbMeasure (integrable_log_norm_sub_circleProbMeasure c a hr).aestronglyMeasurable]
  exact circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (ne_of_gt hr)

/-- Product integrability of `Real.log ‖p.1 - p.2‖` for two circle probability measures. -/
lemma integrable_log_norm_prod_circleProbMeasure (c₁ c₂ : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
      ((circleProbMeasure c₁ r).prod (circleProbMeasure c₂ r)) := by
  have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
      ((circleProbMeasure c₁ r).prod (circleProbMeasure c₂ r)) :=
    (Real.measurable_log.comp (continuous_fst.sub continuous_snd).norm.measurable).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun z => ?_, ?_⟩
  · have h := integrable_log_norm_sub_circleProbMeasure c₂ z hr
    exact h.congr (Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev])
  · set Rmax : ℝ := max 1 (‖c₁ - c₂‖ + 2 * r)
    have hRmax : 1 ≤ Rmax := le_max_left _ _
    have hbd : ∀ z ∈ Metric.closedBall c₁ r,
        ∫ w, ‖Real.log ‖z - w‖‖ ∂(circleProbMeasure c₂ r) ≤ 2 * Real.log Rmax - Real.log r := by
      intro z hz
      have hsub_le : ∀ w ∈ Metric.closedBall c₂ r, ‖z - w‖ ≤ Rmax := by
        intro w hw
        have hz' : ‖z - c₁‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hw' : ‖w - c₂‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        have heq : z - w = (z - c₁) + (c₁ - c₂) - (w - c₂) := by ring
        calc ‖z - w‖ ≤ ‖(z - c₁) + (c₁ - c₂)‖ + ‖w - c₂‖ := by rw [heq]; exact norm_sub_le _ _
          _ ≤ (‖z - c₁‖ + ‖c₁ - c₂‖) + ‖w - c₂‖ := add_le_add (norm_add_le _ _) (le_refl _)
          _ ≤ ‖c₁ - c₂‖ + 2 * r := by linarith
          _ ≤ Rmax := le_max_right _ _
      have hint_w : Integrable (fun w : ℂ => Real.log ‖z - w‖) (circleProbMeasure c₂ r) :=
        (integrable_log_norm_sub_circleProbMeasure c₂ z hr).congr
          (Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev])
      have hae_supp : ∀ᵐ w ∂(circleProbMeasure c₂ r), w ∈ Metric.closedBall c₂ r := by
        rw [ae_iff]; exact circleProbMeasure_supp c₂ hr
      have hle_ae : ∀ᵐ w ∂(circleProbMeasure c₂ r), ‖Real.log ‖z - w‖‖ ≤ 2 * Real.log Rmax - Real.log ‖z - w‖ := by
        filter_upwards [hae_supp] with w hw
        rw [Real.norm_eq_abs]
        have h1 : Real.log ‖z - w‖ ≤ Real.log Rmax := by
          by_cases hzw : ‖z - w‖ = 0
          · rw [hzw, Real.log_zero]; exact Real.log_nonneg hRmax
          · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzw)) (hsub_le w hw)
        rcases le_total 0 (Real.log ‖z - w‖) with hnn | hnp
        · rw [abs_of_nonneg hnn]; linarith
        · rw [abs_of_nonpos hnp]; linarith [Real.log_nonneg hRmax]
      have hsub_int : Integrable (fun w : ℂ => 2 * Real.log Rmax - Real.log ‖z - w‖) (circleProbMeasure c₂ r) :=
        (integrable_const _).sub hint_w
      have hstep := integral_mono_ae hint_w.norm hsub_int hle_ae
      rw [integral_sub (integrable_const _) hint_w, integral_const, probReal_univ, one_smul] at hstep
      have hval : ∫ w, Real.log ‖z - w‖ ∂(circleProbMeasure c₂ r) =
          Real.log r + Real.posLog (r⁻¹ * ‖c₂ - z‖) := by
        have heq : (fun w : ℂ => Real.log ‖z - w‖) = fun w => Real.log ‖w - z‖ := by
          ext w; rw [norm_sub_rev]
        rw [heq]; exact integral_log_norm_sub_circleProbMeasure c₂ z hr
      rw [hval] at hstep
      linarith [Real.posLog_nonneg (x := r⁻¹ * ‖c₂ - z‖)]
    refine (integrable_const (2 * Real.log Rmax - Real.log r)).mono' (hmeas.norm.integral_prod_right') ?_
    filter_upwards [show ∀ᵐ z ∂(circleProbMeasure c₁ r), z ∈ Metric.closedBall c₁ r by
      rw [ae_iff]; exact circleProbMeasure_supp c₁ hr] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hbd z hz

/-- Mutual energy of two circle probability measures:
`= log r` if `c₁ = c₂`, and `≥ log ‖c₁ - c₂‖` if `c₁ ≠ c₂`. -/
lemma logMutualEnergy_circleProbMeasure_ge (c₁ c₂ : ℂ) {r : ℝ} (hr : 0 < r) :
    (c₁ = c₂ → logMutualEnergy (circleProbMeasure c₁ r) (circleProbMeasure c₂ r) = Real.log r) ∧
    (c₁ ≠ c₂ → Real.log ‖c₁ - c₂‖ ≤ logMutualEnergy (circleProbMeasure c₁ r) (circleProbMeasure c₂ r)) := by
  have hint := integrable_log_norm_prod_circleProbMeasure c₁ c₂ hr
  have hfub : logMutualEnergy (circleProbMeasure c₁ r) (circleProbMeasure c₂ r) =
      ∫ z, (Real.log r + Real.posLog (r⁻¹ * ‖c₂ - z‖)) ∂(circleProbMeasure c₁ r) := by
    unfold logMutualEnergy
    rw [MeasureTheory.integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have heq : (fun w : ℂ => Real.log ‖z - w‖) = fun w => Real.log ‖w - z‖ := by ext w; rw [norm_sub_rev]
    rw [heq]; exact integral_log_norm_sub_circleProbMeasure c₂ z hr
  constructor
  · rintro rfl
    rw [hfub]
    have hae : ∀ᵐ z ∂(circleProbMeasure c₁ r), Real.log r + Real.posLog (r⁻¹ * ‖c₁ - z‖) = Real.log r := by
      filter_upwards [show ∀ᵐ z ∂(circleProbMeasure c₁ r), z ∈ Metric.closedBall c₁ r by
        rw [ae_iff]; exact circleProbMeasure_supp c₁ hr] with z hz
      have hle : ‖c₁ - z‖ ≤ r := by
        rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have h1 : r⁻¹ * ‖c₁ - z‖ ≤ 1 := by
        rw [inv_mul_le_iff₀ hr]; linarith
      rw [(Real.posLog_eq_zero_iff (r⁻¹ * ‖c₁ - z‖)).mpr (by rw [abs_of_nonneg (by positivity)]; exact h1), add_zero]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  · intro hne
    rw [hfub]
    have hae : ∀ᵐ z ∂(circleProbMeasure c₁ r), Real.log ‖z - c₂‖ ≤ Real.log r + Real.posLog (r⁻¹ * ‖c₂ - z‖) := by
      haveI := circleProbMeasure_noAtoms c₁ hr
      have hne_ae : ∀ᵐ z ∂(circleProbMeasure c₁ r), z ≠ c₂ := by
        rw [ae_iff]; simpa using measure_singleton (μ := circleProbMeasure c₁ r) c₂
      filter_upwards [hne_ae] with z hzc
      rw [norm_sub_rev]
      have hpos : 0 < ‖c₂ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzc))
      have h1 : Real.log (r⁻¹ * ‖c₂ - z‖) ≤ Real.posLog (r⁻¹ * ‖c₂ - z‖) := le_max_right 0 (Real.log (r⁻¹ * ‖c₂ - z‖))
      rw [Real.log_mul (ne_of_gt (inv_pos.mpr hr)) (ne_of_gt hpos), Real.log_inv] at h1
      linarith
    have hint_rhs : Integrable (fun z : ℂ => Real.log r + Real.posLog (r⁻¹ * ‖c₂ - z‖)) (circleProbMeasure c₁ r) := by
      have h := hint.integral_prod_left
      refine h.congr (Eventually.of_forall fun z => ?_)
      dsimp only
      have heq : (fun w : ℂ => Real.log ‖z - w‖) = fun w => Real.log ‖w - z‖ := by ext w; rw [norm_sub_rev]
      rw [heq]; exact integral_log_norm_sub_circleProbMeasure c₂ z hr
    have hstep := integral_mono_ae (integrable_log_norm_sub_circleProbMeasure c₁ c₂ hr) hint_rhs hae
    rw [integral_log_norm_sub_circleProbMeasure c₁ c₂ hr] at hstep
    have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h1 : Real.log (r⁻¹ * ‖c₁ - c₂‖) ≤ Real.posLog (r⁻¹ * ‖c₁ - c₂‖) := le_max_right 0 (Real.log (r⁻¹ * ‖c₁ - c₂‖))
    rw [Real.log_mul (ne_of_gt (inv_pos.mpr hr)) (ne_of_gt hpos), Real.log_inv] at h1
    linarith

private lemma measure_prod_add_left (μ₁ μ₂ ν : Measure ℂ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν] :
    (μ₁ + μ₂).prod ν = μ₁.prod ν + μ₂.prod ν := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  simp only [Measure.prod_prod, Measure.add_apply, add_mul]

private lemma measure_prod_add_right (μ ν₁ ν₂ : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    μ.prod (ν₁ + ν₂) = μ.prod ν₁ + μ.prod ν₂ := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  simp only [Measure.prod_prod, Measure.add_apply, mul_add]

/-- **Discrete Frostman / Saff–Totik Inequality** (Lemma 6.3 / Proposition 6.4 core):
For any atomless compactly supported probability measure `ν` on `ℂ` with `C_ν`-log-Lipschitz
potential `logPotential ν`, any `C ≥ 1`, any `0 < r ≤ 1/2`, and any `u : Fin C → ℂ`:
`∏_{i < j} ‖u_j - u_i‖^2 ≤ exp(-C^2 I(ν) + C |log r| + 2 C^2 C_ν r (1 + |log r|)) * ∏_i exp(2 C U^ν(u_i))`. -/
theorem discrete_frostman_bound {ν : Measure ℂ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {R_ν C_ν : ℝ} (hR_ν : 0 < R_ν) (hC_ν : 0 ≤ C_ν)
    (hsupp_ν : ν (Metric.closedBall (0 : ℂ) R_ν)ᶜ = 0)
    (hint_νν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (ν.prod ν))
    (hpot_int : ∀ w : ℂ, Integrable (fun v : ℂ => Real.log ‖w - v‖) ν)
    (hlip : ∀ w w' : ℂ, ‖w - w'‖ ≤ 1 / 2 →
      |logPotential ν w - logPotential ν w'| ≤ C_ν * ‖w - w'‖ * (1 + |Real.log ‖w - w'‖|))
    {C : ℕ} (hC : 1 ≤ C) {r : ℝ} (hr0 : 0 < r) (hrhalf : r ≤ 1 / 2) (u : Fin C → ℂ) :
    (∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖ ^ 2) ≤
      Real.exp (-(C : ℝ) ^ 2 * logEnergy ν + (C : ℝ) * |Real.log r| +
        2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|)) *
      ∏ i : Fin C, Real.exp (2 * (C : ℝ) * logPotential ν (u i)) := by
  by_cases hinj : Function.Injective u
  · set μ : Measure ℂ := (ENNReal.ofReal (1 / (C : ℝ))) • ∑ i : Fin C, circleProbMeasure (u i) r
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    have h1C_nn : (0 : ℝ) ≤ 1 / (C : ℝ) := by positivity
    have hμ_univ : μ univ = 1 := by
      unfold μ
      simp only [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply, circleProbMeasure_univ,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h1C_nn]
      have : 1 / (C : ℝ) * (C : ℝ) = 1 := by field_simp [ne_of_gt hC_pos]
      rw [this, ENNReal.ofReal_one]
    haveI : IsProbabilityMeasure μ := ⟨hμ_univ⟩
    haveI : NullSingletonClass μ := ⟨fun w => by
      unfold μ
      simp only [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
      have h0 : ∀ i : Fin C, circleProbMeasure (u i) r {w} = 0 := fun i => by
        haveI := circleProbMeasure_noAtoms (u i) hr0
        exact measure_singleton w
      simp [h0]⟩
    set R : ℝ := 2 * (max R_ν (∑ i : Fin C, ‖u i‖) + 1)
    have hR : 0 < R := by positivity
    have hsupp_μ : μ (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0 := by
      unfold μ
      simp only [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
      have h0 : ∀ i : Fin C, circleProbMeasure (u i) r (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0 := fun i => by
        refine measure_mono_null ?_ (circleProbMeasure_supp (u i) hr0)
        intro z hz
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, dist_eq_norm, not_le] at hz ⊢
        have hle_sum : ‖u i‖ ≤ ∑ j : Fin C, ‖u j‖ :=
          Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_univ i)
        have h1 : ‖z‖ ≤ ‖z - u i‖ + ‖u i‖ := by
          have := norm_add_le (z - u i) (u i); rwa [sub_add_cancel] at this
        have h2 : R / 2 = max R_ν (∑ j : Fin C, ‖u j‖) + 1 := by unfold R; ring
        rw [sub_zero] at hz; have hmax := le_max_right R_ν (∑ j : Fin C, ‖u j‖)
        linarith [hmax, hle_sum, h1, h2, hrhalf, hz]
      simp [h0]
    have hsupp_ν' : ν (Metric.closedBall (0 : ℂ) (R / 2))ᶜ = 0 := by
      refine measure_mono_null ?_ hsupp_ν
      intro z hz
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz ⊢
      have h2 : R / 2 = max R_ν (∑ j : Fin C, ‖u j‖) + 1 := by unfold R; ring
      linarith [le_max_left R_ν (∑ j : Fin C, ‖u j‖)]
    have hint_σν : ∀ i : Fin C, Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
        ((circleProbMeasure (u i) r).prod ν) := by
      intro i
      have hmeas : AEStronglyMeasurable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖)
          ((circleProbMeasure (u i) r).prod ν) :=
        (Real.measurable_log.comp (continuous_fst.sub continuous_snd).norm.measurable).aestronglyMeasurable
      rw [integrable_prod_iff hmeas]
      refine ⟨Eventually.of_forall fun z => hpot_int z, ?_⟩
      set Rmax : ℝ := max 1 (‖u i‖ + r + R_ν)
      have hRmax : 1 ≤ Rmax := le_max_left _ _
      have hbd : ∀ z ∈ Metric.closedBall (u i) r,
          ∫ v, ‖Real.log ‖z - v‖‖ ∂ν ≤
            2 * Real.log Rmax - logPotential ν (u i) + C_ν * r * (1 + |Real.log r|) := by
        intro z hz
        have hz' : ‖z - u i‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hae_ν : ∀ᵐ v ∂ν, v ∈ Metric.closedBall (0 : ℂ) R_ν := by rw [ae_iff]; exact hsupp_ν
        have hle_ae : ∀ᵐ v ∂ν, ‖Real.log ‖z - v‖‖ ≤ 2 * Real.log Rmax - Real.log ‖z - v‖ := by
          filter_upwards [hae_ν] with v hv
          rw [Real.norm_eq_abs]
          have hv' : ‖v‖ ≤ R_ν := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
          have hzv : ‖z - v‖ ≤ Rmax := by
            have heq : z - v = (z - u i) + u i - v := by ring
            calc ‖z - v‖ ≤ ‖(z - u i) + u i‖ + ‖v‖ := by rw [heq]; exact norm_sub_le _ _
              _ ≤ (‖z - u i‖ + ‖u i‖) + ‖v‖ := add_le_add (norm_add_le _ _) (le_refl _)
              _ ≤ ‖u i‖ + r + R_ν := by linarith
              _ ≤ Rmax := le_max_right _ _
          have h1 : Real.log ‖z - v‖ ≤ Real.log Rmax := by
            by_cases h0 : ‖z - v‖ = 0
            · rw [h0, Real.log_zero]; exact Real.log_nonneg hRmax
            · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) hzv
          rcases le_total 0 (Real.log ‖z - v‖) with hnn | hnp
          · rw [abs_of_nonneg hnn]; linarith
          · rw [abs_of_nonpos hnp]; linarith [Real.log_nonneg hRmax]
        have hsub_int : Integrable (fun v : ℂ => 2 * Real.log Rmax - Real.log ‖z - v‖) ν :=
          (integrable_const _).sub (hpot_int z)
        have hstep := integral_mono_ae (hpot_int z).norm hsub_int hle_ae
        rw [integral_sub (integrable_const _) (hpot_int z), integral_const, probReal_univ, one_smul] at hstep
        have hlip_z : logPotential ν (u i) - logPotential ν z ≤ C_ν * r * (1 + |Real.log r|) := by
          by_cases hzu : z = u i
          · subst hzu; simp only [sub_self]; positivity
          · have hnorm_pos : 0 < ‖z - u i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzu)
            have h1 := (abs_le.mp (hlip z (u i) (le_trans hz' hrhalf))).1
            have hmono : ‖z - u i‖ * (1 + |Real.log ‖z - u i‖|) ≤ r * (1 + |Real.log r|) := by
              have hlt1 : ‖z - u i‖ ≤ 1 / 2 := le_trans hz' hrhalf
              rw [abs_of_nonpos (Real.log_nonpos (le_of_lt hnorm_pos) (by linarith)),
                abs_of_nonpos (Real.log_nonpos (le_of_lt hr0) (by linarith))]
              have hmono' : MonotoneOn (fun x : ℝ => x * (1 - Real.log x)) (Ioc 0 (1 / 2)) := by
                apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2))
                · exact (continuousOn_id.mul (continuousOn_const.sub
                    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1)))
                · intro x hx
                  rw [interior_Ioc] at hx
                  have hx0 : x ≠ 0 := ne_of_gt hx.1
                  exact ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx0))).differentiableAt.differentiableWithinAt
                · intro x hx
                  rw [interior_Ioc] at hx
                  have hx0 : x ≠ 0 := ne_of_gt hx.1
                  have hd : HasDerivAt (fun t : ℝ => t * (1 - Real.log t)) (-Real.log x) x := by
                    have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx0))
                    exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; field_simp [hx0]; ring)
                  rw [hd.deriv]
                  linarith [Real.log_nonpos (le_of_lt hx.1) (by linarith [hx.2])]
              exact hmono' ⟨hnorm_pos, hlt1⟩ ⟨hr0, hrhalf⟩ hz'
            have h2 : C_ν * ‖z - u i‖ * (1 + |Real.log ‖z - u i‖|) ≤ C_ν * r * (1 + |Real.log r|) := by
              rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hmono hC_ν
            linarith
        have hpot_z : ∫ v, Real.log ‖z - v‖ ∂ν = logPotential ν z := rfl
        rw [hpot_z] at hstep; linarith [hstep, hlip_z]
      refine (integrable_const (2 * Real.log Rmax - logPotential ν (u i) + C_ν * r * (1 + |Real.log r|))).mono'
        (hmeas.norm.integral_prod_right') ?_
      filter_upwards [show ∀ᵐ z ∂(circleProbMeasure (u i) r), z ∈ Metric.closedBall (u i) r by
        rw [ae_iff]; exact circleProbMeasure_supp (u i) hr0] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hbd z hz
    have hprod_sum_left : ∀ (S : Finset (Fin C)) (σ : Fin C → Measure ℂ) (τ : Measure ℂ)
        [∀ i, IsFiniteMeasure (σ i)] [IsFiniteMeasure τ],
        (∑ i ∈ S, σ i).prod τ = ∑ i ∈ S, (σ i).prod τ := by
      intro S σ τ _ _
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, measure_prod_add_left, ih]
    have hprod_sum_right : ∀ (τ : Measure ℂ) (S : Finset (Fin C)) (σ : Fin C → Measure ℂ)
        [IsFiniteMeasure τ] [∀ i, IsFiniteMeasure (σ i)],
        τ.prod (∑ i ∈ S, σ i) = ∑ i ∈ S, τ.prod (σ i) := by
      intro τ S σ _ _
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, measure_prod_add_right, ih]
    have hint_μμ : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod μ) := by
      unfold μ
      rw [Measure.prod_smul_left, Measure.prod_smul_right, hprod_sum_left]
      refine ((integrable_finset_sum_measure.mpr fun i _ => ?_).smul_measure ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top
      rw [hprod_sum_right]
      exact integrable_finset_sum_measure.mpr fun j _ => integrable_log_norm_prod_circleProbMeasure (u i) (u j) hr0
    have hint_μν : Integrable (fun p : ℂ × ℂ => Real.log ‖p.1 - p.2‖) (μ.prod ν) := by
      unfold μ
      rw [Measure.prod_smul_left, hprod_sum_left]
      exact (integrable_finset_sum_measure.mpr fun i _ => hint_σν i).smul_measure ENNReal.ofReal_ne_top
    have hST := saff_totik_I_1_8_noAtoms (μ := μ) (ν := ν) hR hsupp_μ hsupp_ν'
      (by rw [hμ_univ, measure_univ]) hint_μμ hint_νν hint_μν
    have hE_μ : logEnergy μ = (1 / (C : ℝ) ^ 2) *
        ∑ i : Fin C, ∑ j : Fin C, logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u j) r) := by
      unfold logEnergy logMutualEnergy μ
      rw [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal h1C_nn, smul_eq_mul, smul_eq_mul, hprod_sum_left]
      rw [integral_finset_sum_measure (fun i _ => by
        rw [hprod_sum_right]
        exact integrable_finset_sum_measure.mpr fun j _ => integrable_log_norm_prod_circleProbMeasure (u i) (u j) hr0)]
      have hinner : ∀ i : Fin C, ∫ p, Real.log ‖p.1 - p.2‖ ∂((circleProbMeasure (u i) r).prod (∑ j : Fin C, circleProbMeasure (u j) r)) =
          ∑ j : Fin C, ∫ p, Real.log ‖p.1 - p.2‖ ∂((circleProbMeasure (u i) r).prod (circleProbMeasure (u j) r)) := fun i => by
        rw [hprod_sum_right]
        exact integral_finset_sum_measure fun j _ => integrable_log_norm_prod_circleProbMeasure (u i) (u j) hr0
      simp only [hinner]; ring
    have hE_μ_ge : (1 / (C : ℝ) ^ 2) * ((C : ℝ) * Real.log r +
        2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖) ≤ logEnergy μ := by
      rw [hE_μ]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsplit : ∑ i : Fin C, ∑ j : Fin C, logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u j) r) =
          (∑ i : Fin C, logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u i) r)) +
          (∑ i : Fin C, ∑ j ∈ Finset.univ.filter (· ≠ i), logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u j) r)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := Finset.add_sum_erase (s := Finset.univ)
          (f := fun j : Fin C => logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u j) r)) (Finset.mem_univ i)
        rw [← h1]; congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [eq_comm]
      rw [hsplit]
      have hdiag : ∑ i : Fin C, logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u i) r) =
          (C : ℝ) * Real.log r := by
        have h1 : ∀ i : Fin C, logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u i) r) = Real.log r :=
          fun i => (logMutualEnergy_circleProbMeasure_ge (u i) (u i) hr0).1 rfl
        simp [h1]
      have hoff : 2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖ ≤
          ∑ i : Fin C, ∑ j ∈ Finset.univ.filter (· ≠ i), logMutualEnergy (circleProbMeasure (u i) r) (circleProbMeasure (u j) r) := by
        have hpair : ∑ i : Fin C, ∑ j ∈ Finset.univ.filter (· ≠ i), Real.log ‖u i - u j‖ =
            2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖ := by
          have hlt_gt : ∀ i : Fin C, Finset.univ.filter (· ≠ i) = Finset.Ioi i ∪ Finset.Iio i := by
            intro i; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_Ioi, Finset.mem_Iio, ne_iff_lt_or_gt, or_comm]
          have hdisj : ∀ i : Fin C, Disjoint (Finset.Ioi i) (Finset.Iio i) := fun i =>
            Finset.disjoint_left.mpr fun j hj1 hj2 => by
              simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2; exact absurd (lt_trans hj1 hj2) (lt_irrefl i)
          have hs1 : ∑ i : Fin C, ∑ j ∈ Finset.univ.filter (· ≠ i), Real.log ‖u i - u j‖ =
              (∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u i - u j‖) +
              (∑ i : Fin C, ∑ j ∈ Finset.Iio i, Real.log ‖u i - u j‖) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [hlt_gt i, Finset.sum_union (hdisj i)]
          rw [hs1]
          have hsym : ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u i - u j‖ =
              ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖ :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
          have hswap : ∑ i : Fin C, ∑ j ∈ Finset.Iio i, Real.log ‖u i - u j‖ =
              ∑ j : Fin C, ∑ i ∈ Finset.Ioi j, Real.log ‖u i - u j‖ := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢; exact hp
            · intro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; cases h; rfl
            · intro ⟨j, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio, true_and] at hp
              exact ⟨⟨i, j⟩, by simp [hp], rfl⟩
            · intro ⟨i, j⟩ _; rfl
          rw [hsym, hswap]; ring
        rw [← hpair]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hij : j ≠ i := (Finset.mem_filter.mp hj).2
        exact (logMutualEnergy_circleProbMeasure_ge (u i) (u j) hr0).2 (fun h => hij (hinj h).symm)
      linarith
    have hM_μν : logMutualEnergy μ ν ≤ (1 / (C : ℝ)) * ∑ i : Fin C, logPotential ν (u i) +
        C_ν * r * (1 + |Real.log r|) := by
      have hexp : logMutualEnergy μ ν = (1 / (C : ℝ)) *
          ∑ i : Fin C, ∫ z, logPotential ν z ∂(circleProbMeasure (u i) r) := by
        unfold logMutualEnergy μ
        rw [Measure.prod_smul_left, integral_smul_measure, ENNReal.toReal_ofReal h1C_nn, smul_eq_mul,
          hprod_sum_left, integral_finset_sum_measure fun i _ => hint_σν i]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_prod _ (hint_σν i)]
        rfl
      rw [hexp]
      have hterm : ∀ i : Fin C, ∫ z, logPotential ν z ∂(circleProbMeasure (u i) r) ≤
          logPotential ν (u i) + C_ν * r * (1 + |Real.log r|) := by
        intro i
        have hint_pot : Integrable (logPotential ν) (circleProbMeasure (u i) r) :=
          (hint_σν i).integral_prod_left
        have hae : ∀ᵐ z ∂(circleProbMeasure (u i) r),
            logPotential ν z ≤ logPotential ν (u i) + C_ν * r * (1 + |Real.log r|) := by
          filter_upwards [show ∀ᵐ z ∂(circleProbMeasure (u i) r), z ∈ Metric.closedBall (u i) r by
            rw [ae_iff]; exact circleProbMeasure_supp (u i) hr0] with z hz
          have hz' : ‖z - u i‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          by_cases hzu : z = u i
          · subst hzu; linarith [show 0 ≤ C_ν * r * (1 + |Real.log r|) by positivity]
          · have hnorm_pos : 0 < ‖z - u i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzu)
            have h1 := (abs_le.mp (hlip z (u i) (le_trans hz' hrhalf))).2
            have hmono : ‖z - u i‖ * (1 + |Real.log ‖z - u i‖|) ≤ r * (1 + |Real.log r|) := by
              have hlt1 : ‖z - u i‖ ≤ 1 / 2 := le_trans hz' hrhalf
              rw [abs_of_nonpos (Real.log_nonpos (le_of_lt hnorm_pos) (by linarith)),
                abs_of_nonpos (Real.log_nonpos (le_of_lt hr0) (by linarith))]
              have hmono' : MonotoneOn (fun x : ℝ => x * (1 - Real.log x)) (Ioc 0 (1 / 2)) := by
                apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 (1 / 2))
                · exact (continuousOn_id.mul (continuousOn_const.sub
                    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx.1)))
                · intro x hx; rw [interior_Ioc] at hx; have hx0 : x ≠ 0 := ne_of_gt hx.1
                  exact ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx0))).differentiableAt.differentiableWithinAt
                · intro x hx; rw [interior_Ioc] at hx; have hx0 : x ≠ 0 := ne_of_gt hx.1
                  have hd : HasDerivAt (fun t : ℝ => t * (1 - Real.log t)) (-Real.log x) x := by
                    have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx0))
                    exact h.congr_deriv (by simp only [Pi.sub_apply, id_eq]; field_simp [hx0]; ring)
                  rw [hd.deriv]; linarith [Real.log_nonpos (le_of_lt hx.1) (by linarith [hx.2])]
              exact hmono' ⟨hnorm_pos, hlt1⟩ ⟨hr0, hrhalf⟩ hz'
            have h2 : C_ν * ‖z - u i‖ * (1 + |Real.log ‖z - u i‖|) ≤ C_ν * r * (1 + |Real.log r|) := by
              rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hmono hC_ν
            linarith
        have hstep := integral_mono_ae hint_pot (integrable_const _) hae
        simpa [integral_const, probReal_univ] using hstep
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      have hmul := mul_le_mul_of_nonneg_left hsum_le h1C_nn
      have hcancel : 1 / (C : ℝ) * ((C : ℝ) * (C_ν * r * (1 + |Real.log r|))) = C_ν * r * (1 + |Real.log r|) := by
        field_simp [ne_of_gt hC_pos]
      linarith
    have hlog_ineq : 2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖ ≤
        (-(C : ℝ) ^ 2 * logEnergy ν + (C : ℝ) * |Real.log r| +
          2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|)) +
        ∑ i : Fin C, (2 * (C : ℝ) * logPotential ν (u i)) := by
      have h1 : (1 / (C : ℝ) ^ 2) * ((C : ℝ) * Real.log r +
          2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖) + logEnergy ν ≤
          2 * ((1 / (C : ℝ)) * ∑ i : Fin C, logPotential ν (u i) + C_ν * r * (1 + |Real.log r|)) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (C : ℝ))
      have hC2_ne : (C : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hC_pos)
      have hC_ne : (C : ℝ) ≠ 0 := ne_of_gt hC_pos
      have hlhs : (C : ℝ) ^ 2 * ((1 / (C : ℝ) ^ 2) * ((C : ℝ) * Real.log r +
          2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖) + logEnergy ν) =
          (C : ℝ) * Real.log r + 2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖ +
          (C : ℝ) ^ 2 * logEnergy ν := by field_simp [hC2_ne]
      have hrhs : (C : ℝ) ^ 2 * (2 * ((1 / (C : ℝ)) * ∑ i : Fin C, logPotential ν (u i) +
          C_ν * r * (1 + |Real.log r|))) =
          (∑ i : Fin C, 2 * (C : ℝ) * logPotential ν (u i)) +
          2 * (C : ℝ) ^ 2 * C_ν * r * (1 + |Real.log r|) := by
        rw [← Finset.mul_sum]; field_simp [hC_ne]
      rw [hlhs, hrhs] at h2
      have hneg_r : -(C : ℝ) * Real.log r ≤ (C : ℝ) * |Real.log r| := by
        have := neg_le_abs (Real.log r); nlinarith
      linarith
    have hexp_ineq := Real.exp_le_exp.mpr hlog_ineq
    rw [Real.exp_add, Real.exp_sum] at hexp_ineq
    have hlhs_exp : Real.exp (2 * ∑ i : Fin C, ∑ j ∈ Finset.Ioi i, Real.log ‖u j - u i‖) =
        ∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖ ^ 2 := by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      have hpos : 0 < ‖u j - u i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hij (hinj h).symm)
      rw [show 2 * Real.log ‖u j - u i‖ = Real.log (‖u j - u i‖ ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (pow_pos hpos 2)]
    rwa [hlhs_exp] at hexp_ineq
  · have hzero : ∏ i : Fin C, ∏ j ∈ Finset.Ioi i, ‖u j - u i‖ ^ 2 = 0 := by
      unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨i, j, heq, hne⟩ := hinj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
        rw [heq, sub_self, norm_zero, zero_pow (by norm_num)]
      · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
        rw [heq, sub_self, norm_zero, zero_pow (by norm_num)]
    rw [hzero]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))

end LinearIndependenceLog2Pi2
