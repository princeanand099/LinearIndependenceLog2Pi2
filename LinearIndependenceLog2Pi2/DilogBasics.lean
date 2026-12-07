import ChallengeDefs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Order.Floor

namespace LinearIndependenceLog2Pi2

open scoped BigOperators
open Polynomial Filter

/-! ### 1. Basic Dilogarithm Values -/

theorem dilog_zero : dilog 0 = 0 := by
  unfold dilog
  simp

private lemma hasSum_inv_sq_succ :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simpa using h

theorem dilog_one : dilog 1 = Real.pi ^ 2 / 6 := by
  unfold dilog
  simpa using hasSum_inv_sq_succ.tsum_eq

theorem dilog_neg_one : dilog (-1) = -(Real.pi ^ 2 / 12) := by
  let g : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1) ^ 2
  let f : ℕ → ℝ := fun n => (-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2
  have hg : HasSum g (Real.pi ^ 2 / 6) := hasSum_inv_sq_succ
  have hg_sum : Summable g := hg.summable
  have hg_even_sum : Summable (fun k => g (2 * k)) :=
    hg_sum.comp_injective (fun a b h => by omega)
  have hg_odd_eq : (fun k => g (2 * k + 1)) = fun k => (1 / 4 : ℝ) * g k := by
    ext k
    simp only [g]
    push_cast
    field_simp
    ring
  have hg_odd : HasSum (fun k => g (2 * k + 1)) (Real.pi ^ 2 / 24) := by
    rw [hg_odd_eq]
    have hmul := hg.mul_left (1 / 4 : ℝ)
    convert hmul using 1
    ring
  have hg_split : (∑' k, g (2 * k)) + (∑' k, g (2 * k + 1)) = Real.pi ^ 2 / 6 := by
    rw [tsum_even_add_odd hg_even_sum hg_odd.summable, hg.tsum_eq]
  have hg_even_val : ∑' k, g (2 * k) = Real.pi ^ 2 / 8 := by
    rw [hg_odd.tsum_eq] at hg_split
    linarith
  have hf_even_eq : (fun k => f (2 * k)) = fun k => -g (2 * k) := by
    ext k
    simp only [f, g]
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow]
    ring
  have hf_odd_eq : (fun k => f (2 * k + 1)) = fun k => g (2 * k + 1) := by
    ext k
    simp only [f, g]
    have hpow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, pow_mul]
      norm_num
    rw [hpow]
  have hf_even_sum : Summable (fun k => f (2 * k)) := by
    rw [hf_even_eq]
    exact hg_even_sum.neg
  have hf_odd_sum : Summable (fun k => f (2 * k + 1)) := by
    rw [hf_odd_eq]
    exact hg_odd.summable
  change ∑' n, f n = -(Real.pi ^ 2 / 12)
  rw [← tsum_even_add_odd hf_even_sum hf_odd_sum, hf_even_eq, hf_odd_eq, tsum_neg,
    hg_even_val, hg_odd.tsum_eq]
  ring

/-! ### 2. Irrationality of `exp k` for Nonzero Integers `k` (Niven's Proof) -/

private noncomputable def nivenPoly (n : ℕ) : ℤ[X] :=
  X ^ n * (1 - X) ^ n

private lemma nivenPoly_comp_one_sub (n : ℕ) :
    (nivenPoly n).comp (1 - X) = nivenPoly n := by
  simp only [nivenPoly, mul_comp, pow_comp, X_comp, sub_comp, one_comp]
  ring

private lemma iterate_derivative_comp_one_sub (p : ℤ[X]) :
    ∀ j : ℕ, derivative^[j] (p.comp (1 - X)) =
      C ((-1 : ℤ) ^ j) * (derivative^[j] p).comp (1 - X)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_comp_one_sub p j,
      derivative_C_mul, derivative_comp, derivative_sub, derivative_one, derivative_X,
      Function.iterate_succ_apply']
    rw [pow_succ, map_mul, map_neg, map_one]
    ring

private lemma eval_zero_iterate_derivative (p : ℤ[X]) (j : ℕ) :
    (derivative^[j] p).eval 0 = (j.factorial : ℤ) * p.coeff j := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]

private lemma factorial_dvd_nivenPoly_eval_zero (n j : ℕ) :
    (n.factorial : ℤ) ∣ (derivative^[j] (nivenPoly n)).eval 0 := by
  rw [eval_zero_iterate_derivative]
  by_cases h : j < n
  · have hcoeff : (nivenPoly n).coeff j = 0 := by
      simp [nivenPoly, coeff_X_pow_mul', h]
    rw [hcoeff, mul_zero]
    exact dvd_zero _
  · push Not at h
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial h)) _

private lemma factorial_dvd_nivenPoly_eval_one (n j : ℕ) :
    (n.factorial : ℤ) ∣ (derivative^[j] (nivenPoly n)).eval 1 := by
  have hcomp := congrArg (fun q => (derivative^[j] q).eval 0) (nivenPoly_comp_one_sub n)
  rw [iterate_derivative_comp_one_sub] at hcomp
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X, sub_zero] at hcomp
  have hval : (derivative^[j] (nivenPoly n)).eval 1 =
      (-1 : ℤ) ^ j * (derivative^[j] (nivenPoly n)).eval 0 := by
    rw [← hcomp, ← mul_assoc, ← mul_pow]
    simp
  rw [hval]
  exact dvd_mul_of_dvd_right (factorial_dvd_nivenPoly_eval_zero n j) _

private lemma nivenPoly_natDegree_le (n : ℕ) : (nivenPoly n).natDegree ≤ 2 * n := by
  have h1 : (X ^ n : ℤ[X]).natDegree ≤ n := natDegree_X_pow_le n
  have hdeg1 : (1 - X : ℤ[X]).natDegree = 1 := by
    have heq : (1 - X : ℤ[X]) = -(X - C (1 : ℤ)) := by
      rw [map_one]; ring
    rw [heq, natDegree_neg, natDegree_X_sub_C]
  have h2 : ((1 - X : ℤ[X]) ^ n).natDegree ≤ n := by
    calc ((1 - X : ℤ[X]) ^ n).natDegree
        ≤ n * (1 - X : ℤ[X]).natDegree := natDegree_pow_le
      _ = n := by rw [hdeg1, mul_one]
  calc (nivenPoly n).natDegree
      ≤ (X ^ n : ℤ[X]).natDegree + ((1 - X : ℤ[X]) ^ n).natDegree := natDegree_mul_le
    _ ≤ n + n := Nat.add_le_add h1 h2
    _ = 2 * n := by omega

private lemma telescoping_deriv_sum (Q : ℝ[X]) (c x : ℝ) :
    ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m + 1 - j) * (derivative^[j] Q).eval x) +
      (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x) =
      c ^ (m + 1) * Q.eval x + (-1 : ℝ) ^ m * (derivative^[m + 1] Q).eval x
  | 0 => by simp
  | m + 1 => by
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ]
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * c ^ (m + 1 + 1 - j) * (derivative^[j] Q).eval x =
        c * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * c ^ (m + 1 - j) * (derivative^[j] Q).eval x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 + 1 - j = (m + 1 - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    have h2 : ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * c ^ (m + 1 - j) * (derivative^[j + 1] Q).eval x =
        c * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [h1, h2]
    have ih := telescoping_deriv_sum Q c x m
    have hsub1 : m + 1 + 1 - (m + 1) = 1 := by omega
    have hsub2 : m + 1 - (m + 1) = 0 := by omega
    rw [hsub1, hsub2, pow_one, pow_zero]
    calc
      c * (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m + 1 - j) * (derivative^[j] Q).eval x) +
          (-1 : ℝ) ^ (m + 1) * c * (derivative^[m + 1] Q).eval x +
        (c * (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x) +
          (-1 : ℝ) ^ (m + 1) * 1 * (derivative^[m + 1 + 1] Q).eval x)
        = c * ((∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m + 1 - j) * (derivative^[j] Q).eval x) +
               (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x)) +
          (-1 : ℝ) ^ (m + 1) * c * (derivative^[m + 1] Q).eval x +
          (-1 : ℝ) ^ (m + 1) * (derivative^[m + 1 + 1] Q).eval x := by ring
      _ = c * (c ^ (m + 1) * Q.eval x + (-1 : ℝ) ^ m * (derivative^[m + 1] Q).eval x) +
          (-1 : ℝ) ^ (m + 1) * c * (derivative^[m + 1] Q).eval x +
          (-1 : ℝ) ^ (m + 1) * (derivative^[m + 1 + 1] Q).eval x := by rw [ih]
      _ = c ^ (m + 1 + 1) * Q.eval x + (-1 : ℝ) ^ (m + 1) * (derivative^[m + 1 + 1] Q).eval x := by
          rw [pow_succ, pow_succ]
          ring

private noncomputable def nivenAntideriv (Q : ℝ[X]) (m : ℕ) (c x : ℝ) : ℝ :=
  Real.exp (c * x) *
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j] Q).eval x

private lemma hasDerivAt_nivenAntideriv (Q : ℝ[X]) (m : ℕ) (hm : Q.natDegree ≤ m) (c x : ℝ) :
    HasDerivAt (nivenAntideriv Q m c) (c ^ (m + 1) * Real.exp (c * x) * Q.eval x) x := by
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * x) * c) x := by
    have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact (Real.hasDerivAt_exp (c * x)).comp x hlin
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j] Q).eval t)
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x) x := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hpoly : HasDerivAt (fun t : ℝ => (derivative^[j] Q).eval t)
        ((derivative^[j + 1] Q).eval x) x := by
      rw [Function.iterate_succ_apply']
      exact (derivative^[j] Q).hasDerivAt x
    exact hpoly.const_mul _
  have hmul : HasDerivAt (nivenAntideriv Q m c)
      (Real.exp (c * x) * c *
        (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j] Q).eval x) +
      Real.exp (c * x) *
        (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x))
      x := hexp.mul hsum
  have hzero : derivative^[m + 1] Q = 0 :=
    iterate_derivative_eq_zero (Nat.lt_succ_of_le hm)
  have htele := telescoping_deriv_sum Q c x m
  rw [hzero, eval_zero, mul_zero, add_zero] at htele
  have hfactor :
      Real.exp (c * x) * c *
        (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j] Q).eval x) +
      Real.exp (c * x) *
        (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x) =
      Real.exp (c * x) *
        ((∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m + 1 - j) * (derivative^[j] Q).eval x) +
         (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * c ^ (m - j) * (derivative^[j + 1] Q).eval x)) := by
    rw [mul_add, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : m + 1 - j = (m - j) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [hfactor, htele] at hmul
  convert hmul using 1
  ring

private lemma exp_nat_pos_irrational (k : ℕ) (hk : 0 < k) : Irrational (Real.exp (k : ℝ)) := by
  rintro ⟨r, hr⟩
  set p : ℤ := r.num
  set q : ℕ := r.den
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr r.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpq : (q : ℝ) * Real.exp (k : ℝ) = (p : ℝ) := by
    have hcast : (r : ℝ) = (p : ℝ) / (q : ℝ) := Rat.cast_def r
    rw [← hr, hcast, mul_div_cancel₀ _ (ne_of_gt hq_pos)]
  have htend : Tendsto
      (fun n : ℕ => ((q : ℝ) * (k : ℝ) * Real.exp (k : ℝ)) * (((k : ℝ) ^ 2) ^ n / (n.factorial : ℝ)))
      atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop ((k : ℝ) ^ 2)).const_mul
      ((q : ℝ) * (k : ℝ) * Real.exp (k : ℝ))
  have hev := (tendsto_order.mp htend).2 1 zero_lt_one
  obtain ⟨n, hn⟩ := hev.exists
  let P : ℤ[X] := nivenPoly n
  let Q : ℝ[X] := P.map (Int.castRingHom ℝ)
  have hQ_deg : Q.natDegree ≤ 2 * n := by
    calc Q.natDegree ≤ P.natDegree := natDegree_map_le
      _ ≤ 2 * n := nivenPoly_natDegree_le n
  have hQ_eval : ∀ x : ℝ, Q.eval x = x ^ n * (1 - x) ^ n := by
    intro x
    simp [Q, P, nivenPoly]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (nivenAntideriv Q (2 * n) (k : ℝ))
        ((k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x) x :=
    fun x _ => hasDerivAt_nivenAntideriv Q (2 * n) hQ_deg (k : ℝ) x
  have hcont : Continuous (fun x : ℝ => (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x) := by
    fun_prop
  have hftc : ∫ x in (0 : ℝ)..1, (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x =
      nivenAntideriv Q (2 * n) (k : ℝ) 1 - nivenAntideriv Q (2 * n) (k : ℝ) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  -- Positivity of the integral
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1,
      (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x := by
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn ?_ ?_
    · intro x hx
      rw [hQ_eval]
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      positivity
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [hQ_eval]
      have hhalf : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
      have hhalf' : (0 : ℝ) < 1 - (1 / 2 : ℝ) := by norm_num
      positivity
  -- Upper bound on the integral
  have hint_le : ∫ x in (0 : ℝ)..1,
      (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x ≤
      (k : ℝ) ^ (2 * n + 1) * Real.exp (k : ℝ) := by
    have hle : ∫ x in (0 : ℝ)..1,
        (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x ≤
        ∫ _x in (0 : ℝ)..1, (k : ℝ) ^ (2 * n + 1) * Real.exp (k : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
        intervalIntegrable_const fun x hx => ?_
      rw [hQ_eval]
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hpoly_le : x ^ n * (1 - x) ^ n ≤ 1 := by
        have h1 : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
        have h2 : (1 - x) ^ n ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hx1) (by linarith)
        nlinarith [pow_nonneg hx0 n]
      have hexp_le : Real.exp ((k : ℝ) * x) ≤ Real.exp (k : ℝ) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      have hkp : 0 ≤ (k : ℝ) ^ (2 * n + 1) := by positivity
      have hexp_nn : 0 ≤ Real.exp ((k : ℝ) * x) := (Real.exp_pos _).le
      calc (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * (x ^ n * (1 - x) ^ n)
          ≤ (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * 1 :=
            mul_le_mul_of_nonneg_left hpoly_le (mul_nonneg hkp hexp_nn)
        _ = (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) := mul_one _
        _ ≤ (k : ℝ) ^ (2 * n + 1) * Real.exp (k : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_le hkp
    simpa using hle
  -- Integrality of (q / n!) * (F(1) - F(0))
  have hsum_dvd_one : (n.factorial : ℤ) ∣
      ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℤ) ^ j * (k : ℤ) ^ (2 * n - j) * (derivative^[j] P).eval 1 :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (factorial_dvd_nivenPoly_eval_one n j) _
  have hsum_dvd_zero : (n.factorial : ℤ) ∣
      ∑ j ∈ Finset.range (2 * n + 1),
        (-1 : ℤ) ^ j * (k : ℤ) ^ (2 * n - j) * (derivative^[j] P).eval 0 :=
    Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (factorial_dvd_nivenPoly_eval_zero n j) _
  obtain ⟨A, hA⟩ := hsum_dvd_one
  obtain ⟨B, hB⟩ := hsum_dvd_zero
  have hmap_deriv : ∀ j : ℕ, derivative^[j] Q = (derivative^[j] P).map (Int.castRingHom ℝ) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_map]
  have hF1 : nivenAntideriv Q (2 * n) (k : ℝ) 1 =
      Real.exp (k : ℝ) * ((n.factorial : ℝ) * (A : ℝ)) := by
    unfold nivenAntideriv
    rw [mul_one]
    congr 1
    have hcast :
        (∑ j ∈ Finset.range (2 * n + 1),
          (-1 : ℝ) ^ j * (k : ℝ) ^ (2 * n - j) * (derivative^[j] Q).eval 1) =
        ((∑ j ∈ Finset.range (2 * n + 1),
          (-1 : ℤ) ^ j * (k : ℤ) ^ (2 * n - j) * (derivative^[j] P).eval 1 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmap_deriv j, eval_map]
      simp [eval₂_eq_eval_map]
    rw [hcast, hA]
    push_cast
    ring
  have hF0 : nivenAntideriv Q (2 * n) (k : ℝ) 0 = (n.factorial : ℝ) * (B : ℝ) := by
    unfold nivenAntideriv
    rw [mul_zero, Real.exp_zero, one_mul]
    have hcast :
        (∑ j ∈ Finset.range (2 * n + 1),
          (-1 : ℝ) ^ j * (k : ℝ) ^ (2 * n - j) * (derivative^[j] Q).eval 0) =
        ((∑ j ∈ Finset.range (2 * n + 1),
          (-1 : ℤ) ^ j * (k : ℤ) ^ (2 * n - j) * (derivative^[j] P).eval 0 : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmap_deriv j, eval_map]
      simp [eval₂_eq_eval_map]
    rw [hcast, hB]
    push_cast
    ring
  -- Combine into 0 < (p * A - q * B : ℤ) < 1
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let N : ℤ := p * A - (q : ℤ) * B
  have hN_eq : (N : ℝ) =
      (q : ℝ) * (∫ x in (0 : ℝ)..1,
        (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x) / (n.factorial : ℝ) := by
    rw [hftc, hF1, hF0]
    have h1 : (q : ℝ) * (Real.exp (k : ℝ) * ((n.factorial : ℝ) * (A : ℝ)) -
        (n.factorial : ℝ) * (B : ℝ)) =
        (n.factorial : ℝ) * ((q : ℝ) * Real.exp (k : ℝ) * (A : ℝ) - (q : ℝ) * (B : ℝ)) := by
      ring
    rw [h1, hpq, mul_div_cancel_left₀ _ (ne_of_gt hfac_pos)]
    simp only [N]
    push_cast
    ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    rw [hN_eq]
    positivity
  have hN_lt_one : (N : ℝ) < 1 := by
    rw [hN_eq]
    calc (q : ℝ) * (∫ x in (0 : ℝ)..1,
            (k : ℝ) ^ (2 * n + 1) * Real.exp ((k : ℝ) * x) * Q.eval x) / (n.factorial : ℝ)
        ≤ (q : ℝ) * ((k : ℝ) ^ (2 * n + 1) * Real.exp (k : ℝ)) / (n.factorial : ℝ) := by
          gcongr
      _ = ((q : ℝ) * (k : ℝ) * Real.exp (k : ℝ)) * (((k : ℝ) ^ 2) ^ n / (n.factorial : ℝ)) := by
          rw [pow_succ, pow_mul]
          ring
      _ < 1 := hn
  have hN_int_pos : 0 < N := Int.cast_pos.mp hN_pos
  have hN_int_lt : N < 1 := by exact_mod_cast hN_lt_one
  omega

theorem exp_int_irrational (k : ℤ) (hk : k ≠ 0) : Irrational (Real.exp (k : ℝ)) := by
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hpos' : 0 < (-k).toNat := by omega
    have hirr := exp_nat_pos_irrational (-k).toNat hpos'
    have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
      have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hcast, Real.exp_neg] at hirr
    simpa using hirr.inv
  · have hpos' : 0 < k.toNat := by omega
    have hirr := exp_nat_pos_irrational k.toNat hpos'
    have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rwa [hcast] at hirr

/-! ### 3. Consequences for `log(1 - 1/z)` and the Unified Theorem -/

theorem log_rat_ne_rat (z : ℤ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz2 : z ≠ 2)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (a : ℝ) + (b : ℝ) * Real.log (1 - 1 / (z : ℝ)) ≠ 0 := by
  intro heq
  have hz_ne : (z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz0
  have harg_pos : 0 < 1 - 1 / (z : ℝ) := by
    have hz_cases : z ≤ -1 ∨ 3 ≤ z := by omega
    rcases hz_cases with hle | hge
    · have hz_neg : (z : ℝ) ≤ -1 := by exact_mod_cast hle
      have hdiv_neg : 1 / (z : ℝ) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
      linarith
    · have hz_ge : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hge
      have hdiv_lt : 1 / (z : ℝ) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
  have harg_ne_one : 1 - 1 / (z : ℝ) ≠ 1 := by
    intro h1
    have : 1 / (z : ℝ) = 0 := by linarith
    exact one_div_ne_zero hz_ne this
  have hlog_ne : Real.log (1 - 1 / (z : ℝ)) ≠ 0 := by
    intro hlog
    have := Real.exp_log harg_pos
    rw [hlog, Real.exp_zero] at this
    exact harg_ne_one this.symm
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero] at heq
    have ha : a = 0 := Int.cast_eq_zero.mp heq
    exact hab.elim (fun h => h ha) (fun h => h rfl)
  · by_cases ha : a = 0
    · subst ha
      simp only [Int.cast_zero, zero_add] at heq
      rcases mul_eq_zero.mp heq with hb' | hlog'
      · exact hb (Int.cast_eq_zero.mp hb')
      · exact hlog_ne hlog'
    · have ha_eq : (a : ℝ) = -((b : ℝ) * Real.log (1 - 1 / (z : ℝ))) := by linarith
      have hexp_eq : Real.exp (a : ℝ) = (1 - 1 / (z : ℝ)) ^ (-b : ℤ) := by
        rw [ha_eq]
        have h1 : -((b : ℝ) * Real.log (1 - 1 / (z : ℝ))) =
            ((-b : ℤ) : ℝ) * Real.log (1 - 1 / (z : ℝ)) := by
          push_cast; ring
        rw [h1, mul_comm, ← Real.rpow_def_of_pos harg_pos, Real.rpow_intCast]
      let r : ℚ := (1 - 1 / (z : ℚ)) ^ (-b : ℤ)
      have hr_cast : (r : ℝ) = Real.exp (a : ℝ) := by
        rw [hexp_eq]
        simp only [r]
        push_cast
        rfl
      exact exp_int_irrational a ha ⟨r, hr_cast⟩

theorem corollary_of_unified
    (h : LinearIndependent ℚ
      (![(1 : ℝ), Real.log (1 - 1 / ((-1 : ℤ) : ℝ)), dilog (1 / ((-1 : ℤ) : ℝ))] : Fin 3 → ℝ)) :
    LinearIndependent ℚ (![(1 : ℝ), Real.log 2, Real.pi ^ 2] : Fin 3 → ℝ) ∧
    Irrational (Real.pi ^ 2 / Real.log 2) ∧
    Irrational (Real.log 2 + Real.pi ^ 2) := by
  have h1 : (1 - 1 / ((-1 : ℤ) : ℝ)) = 2 := by norm_num
  have h2 : (1 / ((-1 : ℤ) : ℝ)) = -1 := by norm_num
  rw [h1, h2, dilog_neg_one] at h
  have h_li : LinearIndependent ℚ (![(1 : ℝ), Real.log 2, Real.pi ^ 2] : Fin 3 → ℝ) := by
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    let g' : Fin 3 → ℚ := ![g 0, g 1, -12 * g 2]
    have hg' : ∑ i : Fin 3, g' i • (![(1 : ℝ), Real.log 2, -(Real.pi ^ 2 / 12)] : Fin 3 → ℝ) i = 0 := by
      simp [Fin.sum_univ_three, g', Rat.smul_def] at hg ⊢
      linarith
    have hzero := h g' hg'
    intro i
    fin_cases i
    · simpa [g'] using hzero 0
    · simpa [g'] using hzero 1
    · have h2z : -12 * g 2 = 0 := by simpa [g'] using hzero 2
      change g 2 = 0
      linarith
  have h_li_iff := Fintype.linearIndependent_iff.mp h_li
  have hlog2_ne : Real.log 2 ≠ 0 := by
    exact ne_of_gt (Real.log_pos (by norm_num))
  refine ⟨h_li, ?_, ?_⟩
  · rintro ⟨r, hr⟩
    have hrel : (0 : ℚ) • (1 : ℝ) + (-r : ℚ) • Real.log 2 + (1 : ℚ) • Real.pi ^ 2 = 0 := by
      have hpi : Real.pi ^ 2 = (r : ℝ) * Real.log 2 := by
        rw [hr, div_mul_cancel₀ _ hlog2_ne]
      simp only [Rat.smul_def]
      push_cast
      linarith
    have hzero := h_li_iff ![0, -r, 1] (by
      simpa [Fin.sum_univ_three] using hrel)
    have h10 : (1 : ℚ) = 0 := by simpa using hzero 2
    norm_num at h10
  · rintro ⟨r, hr⟩
    have hrel : (-r : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.log 2 + (1 : ℚ) • Real.pi ^ 2 = 0 := by
      simp only [Rat.smul_def]
      push_cast
      linarith
    have hzero := h_li_iff ![-r, 1, 1] (by
      simpa [Fin.sum_univ_three] using hrel)
    have h10 : (1 : ℚ) = 0 := by simpa using hzero 2
    norm_num at h10

end LinearIndependenceLog2Pi2
